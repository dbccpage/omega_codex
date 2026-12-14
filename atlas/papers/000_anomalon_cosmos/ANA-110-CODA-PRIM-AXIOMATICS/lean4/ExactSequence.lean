/-
Paper 000, Tier 2: exact sequence by construction.

For any descended closure map kappa : Q1 -> Z, define H1 as its kernel
and im(kappa) as its range.  The inclusion H1 -> Q1 lands exactly in
the kernel of the projection Q1 -> im(kappa), and that projection is
surjective by definition of range.
-/

def l000_Kernel {Q Z : Type} [Zero Z] (kappa : Q → Z) : Type :=
  {q : Q // kappa q = 0}

def l000_Range {Q Z : Type} (kappa : Q → Z) : Type :=
  {z : Z // ∃ q : Q, kappa q = z}

def l000_kernel_inclusion {Q Z : Type} [Zero Z] (kappa : Q → Z) :
    l000_Kernel kappa → Q :=
  fun k => k.1

def l000_kappa_to_range {Q Z : Type} (kappa : Q → Z) :
    Q → l000_Range kappa :=
  fun q => ⟨kappa q, ⟨q, rfl⟩⟩

theorem kernel_range_exact_by_construction {Q Z : Type} [Zero Z] (kappa : Q → Z) :
    (∀ k : l000_Kernel kappa,
        kappa (l000_kernel_inclusion kappa k) = 0)
      ∧ (∀ q : Q,
        kappa q = 0 → ∃ k : l000_Kernel kappa,
          l000_kernel_inclusion kappa k = q)
      ∧ (∀ r : l000_Range kappa,
        ∃ q : Q, l000_kappa_to_range kappa q = r) := by
  constructor
  · intro k
    exact k.2
  constructor
  · intro q hq
    exact ⟨⟨q, hq⟩, rfl⟩
  · intro r
    rcases r with ⟨z, ⟨q, hq⟩⟩
    cases hq
    exact ⟨q, rfl⟩

#print axioms kernel_range_exact_by_construction
