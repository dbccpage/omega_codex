--- yaml
title: architecture_diagram
file_name: architecture_diagram.md
file_location: ~/anomalon/anomalon_kernel/domain/invariants/architecture_diagram.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Anomalon Epistemic Refinery: Architectural Topography

This diagram maps the flow of "News" from Raw Noise to Crystal Truth.

## The Ingestion Cycle (Functor F)

```mermaid
graph TD
    %% Tier 0: The World
    World[The World (Noise)] -->|HTML Packet| T0[T0: The Master]
    
    subgraph "Phase Alpha: Ingestion"
        T0 -->|strip_dross| Text[Text Prime]
        Text -->|decompose| Claims[Atomic Claims]
        
        subgraph "Lambda 171: Manifold Lifting"
            Claims -->|lift| Latent[Latent Truth Manifold]
            Latent -->|Vector| Vec[Semantic Vector]
            Latent -->|Entropy| Ent[Causal Entropy]
        end
    end
    
    subgraph "Phase Beta: The Diamond Press"
        Latent -->|Attack| Jester[T4: Jester Engine]
        Jester -->|Magic Gap| Magic[Magic Metrics]
        
        Magic -- "M_gap > 0.4" --> Dross[Dross / Bullshit]
        Magic -- "M_gap < 0.4" --> Verified[Stabilizer State]
    end
    
    subgraph "Phase 2: The Adjunction Bridge"
        Verified -->|Project (T8)| RU[Russian Manifold]
        Verified -->|Project (T8)| EN[English Manifold]
        
        RU -->|Re-Lift| Check[Invariance Check]
        EN -->|Re-Lift| Check
        
        Check -- "Fidelity < 0.9" --> Tear[Narrative Tear (Cohomology != 0)]
        Check -- "Fidelity > 0.9" --> Crystal[Crystallized Truth]
    end
    
    subgraph "Meta-Layers"
        Tear -->|Log| M13[Meta-13: Cohomology]
        Crystal -->|Pedagogy| M7[Meta-7: Blog Post]
    end
```

## The Class Hierarchy (Types)

```mermaid
classDiagram
    class LatentTruth {
        +List[float] vector
        +float causal_entropy
        +str modality
        +str source_hash
    }

    class MagicMetrics {
        +float intrinsic_complexity
        +float extrinsic_support
        +float magic_gap
        +str verdict
    }

    class ObstructionClass {
        +int n
        +float value
        +str cause
        +bool is_trivial
    }

    class Adjunction {
        +Functor L
        +Functor R
        +NatTrans unit
        +NatTrans counit
        +measure_fidelity()
    }

    LatentTruth --> MagicMetrics : Verified By
    Adjunction --> ObstructionClass : Generates
```
