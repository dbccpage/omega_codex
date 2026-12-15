/-
Paper 000, Tier 3: declared observer-family kernel order.

An observer is represented by its report type and report map.  Kernel
inclusion O <= P means that whenever O identifies two core classes, P
also identifies them.  This relation is reflexive and transitive, and
antisymmetry holds after quotienting observers by equality of kernels.
-/

structure l000_Observer (Q : Type) where
  Report : Type
  map : Q → Report

def l000_KernelLe {Q : Type} (O P : l000_Observer Q) : Prop :=
  ∀ x y : Q, O.map x = O.map y → P.map x = P.map y

def l000_SameKernel {Q : Type} (O P : l000_Observer Q) : Prop :=
  l000_KernelLe O P ∧ l000_KernelLe P O

theorem observer_kernel_preorder {Q I : Type}
    (family : I → l000_Observer Q) :
    (∀ i : I, l000_KernelLe (family i) (family i))
      ∧ (∀ i j k : I,
        l000_KernelLe (family i) (family j) →
        l000_KernelLe (family j) (family k) →
        l000_KernelLe (family i) (family k))
      ∧ (∀ i j : I,
        l000_KernelLe (family i) (family j) →
        l000_KernelLe (family j) (family i) →
        l000_SameKernel (family i) (family j)) := by
  constructor
  · intro i x y hxy
    exact hxy
  constructor
  · intro i j k hij hjk x y hxy
    exact hjk x y (hij x y hxy)
  · intro i j hij hji
    exact ⟨hij, hji⟩

theorem observer_same_kernel_equivalence {Q : Type} :
    Equivalence (@l000_SameKernel Q) := by
  constructor
  · intro O
    exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  · intro O P h
    exact ⟨h.2, h.1⟩
  · intro O P R hOP hPR
    exact ⟨
      fun x y hxy => hPR.1 x y (hOP.1 x y hxy),
      fun x y hxy => hOP.2 x y (hPR.2 x y hxy)
    ⟩

#print axioms observer_kernel_preorder
#print axioms observer_same_kernel_equivalence
