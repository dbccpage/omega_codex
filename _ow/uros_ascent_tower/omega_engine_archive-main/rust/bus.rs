//! --- yaml
//! title: bus
//! file_name: bus.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/bus.rs
//! status: Useful
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use std::{any::{Any, TypeId}, collections::HashMap, sync::Arc};
use futures::future::BoxFuture;
use futures::FutureExt;
use tracing::{event, Level};

pub type Effect = Result<(), anyhow::Error>;
pub type Handler<E> = Arc<dyn Fn(E) -> BoxFuture<'static, Effect> + Send + Sync>;

// Type-erased handler wrapper
type ErasedHandler = Arc<dyn Fn(&dyn Any) -> BoxFuture<'static, Effect> + Send + Sync>;

pub struct CategoricalBus {
    // Registry: Event TypeId -> List of Handlers
    reg: HashMap<TypeId, Vec<ErasedHandler>>,
}

impl CategoricalBus {
    pub fn new() -> Self {
        Self { reg: HashMap::new() }
    }

    pub fn subscribe<E: 'static + Clone + Send + Sync>(
        &mut self,
        h: Handler<E>,
    ) {
        let key = TypeId::of::<E>();
        
        // Wrap the typed handler in a type-erased closure
        let erased_handler: ErasedHandler = Arc::new(move |ev: &dyn Any| {
            // Downcast to specific event type E
            // This is safe because we only store this handler under TypeId::of::<E>()
            if let Some(event) = ev.downcast_ref::<E>() {
                let event_clone = event.clone();
                // Invoke the original typed handler
                h(event_clone)
            } else {
                // This should be unreachable if the registry is consistent
                Box::pin(async { 
                    Err(anyhow::anyhow!("Type mismatch in CategoricalBus handler dispatch")) 
                })
            }
        });

        self.reg.entry(key).or_default().push(erased_handler);
        event!(Level::DEBUG, event_type=%std::any::type_name::<E>(), "bus.subscribed");
    }

    pub async fn publish<E: 'static + Send + Sync>(&self, event: E) -> Effect {
        let event_type_name = std::any::type_name::<E>();
        event!(Level::INFO, event_type=%event_type_name, "bus.publish.start");
        
        let key = TypeId::of::<E>();
        
        if let Some(handlers) = self.reg.get(&key) {
            let event_any = &event as &dyn Any;
            
            // Sequentially invoke handlers
            // In a real actor system, these might be spawned concurrently
            for handler in handlers {
                if let Err(e) = handler(event_any).await {
                    event!(Level::ERROR, event_type=%event_type_name, error=%e, "bus.handler_failed");
                    return Err(e);
                }
            }
            event!(Level::DEBUG, event_type=%event_type_name, handlers=handlers.len(), "bus.publish.complete");
        } else {
             event!(Level::WARN, event_type=%event_type_name, "bus.publish.no_subscribers");
        }
        
        Ok(())
    }
}

// Default implementation
impl Default for CategoricalBus {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use anyhow::anyhow;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Clone)]
    struct TestEvent {
        value: i32,
    }

    #[derive(Clone)]
    struct ThreatEvent {
        payload: String,
    }

    #[tokio::test]
    async fn test_bus_publish_no_subscribers() {
        let bus = CategoricalBus::new();
        // Red team: ensuring the bus gracefully handles published events with no topology (subscribers)
        let result = bus.publish(TestEvent { value: 42 }).await;
        assert!(result.is_ok(), "Publishing without subscribers should not error");
    }

    #[tokio::test]
    async fn test_bus_subscribe_and_publish() {
        let mut bus = CategoricalBus::new();
        let counter = Arc::new(AtomicUsize::new(0));
        let counter_clone = counter.clone();

        bus.subscribe::<TestEvent>(Arc::new(move |ev| {
            let c = counter_clone.clone();
            Box::pin(async move {
                c.fetch_add(ev.value as usize, Ordering::SeqCst);
                Ok(())
            })
        }));

        assert!(bus.publish(TestEvent { value: 10 }).await.is_ok());
        assert_eq!(counter.load(Ordering::SeqCst), 10);
    }

    #[tokio::test]
    async fn test_bus_handler_failure_propagation() {
        let mut bus = CategoricalBus::new();

        bus.subscribe::<ThreatEvent>(Arc::new(move |ev| {
            Box::pin(async move {
                if ev.payload == "MALICIOUS" {
                    Err(anyhow!("Threat detected and isolated"))
                } else {
                    Ok(())
                }
            })
        }));

        let good_result = bus.publish(ThreatEvent { payload: "SAFE".to_string() }).await;
        assert!(good_result.is_ok());

        let bad_result = bus.publish(ThreatEvent { payload: "MALICIOUS".to_string() }).await;
        assert!(bad_result.is_err());
        assert_eq!(bad_result.unwrap_err().to_string(), "Threat detected and isolated");
    }
}
