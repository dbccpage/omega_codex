import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.HereditySections

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LocalBijection.InduceLc
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place)
open InducedSectionsHeredity (IsAdmissibleParabolicEquivariant Ind exists_points)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} {h : m + m' = n} {τ σ : Adm v m} {τ' σ' : Adm v m'} {e : Level v}

variable (h τ τ')
def space : Submodule ℂ (GLv v n → τ.V ⊗[ℂ] τ'.V) where
  carrier := {f | IsAdmissibleParabolicEquivariant h τ τ' f ∧ ∃ e : Level v, ∀ κ ∈ e.grp n, ∀ g, f (g * κ) = f g}
  add_mem' := by
    rintro f f' ⟨a, e, b⟩ ⟨a', e', b'⟩
    obtain ⟨d, c, c'⟩ := e.exists_le e'
    exact ⟨fun y _ _ g H => by rw [Pi.add_apply, Pi.add_apply, a _ _ _ _ H, a' _ _ _ _ H, map_add],
      d, fun κ H g => by rw [Pi.add_apply, Pi.add_apply, b _ (Level.mono c H), b' _ (Level.mono c' H)]⟩
  zero_mem' := ⟨fun _ _ _ _ _ => (map_zero _).symm, (Level.nonempty v).elim fun e => ⟨e, fun _ _ _ => rfl⟩⟩
  smul_mem' := by
    rintro c f ⟨a, e, b⟩
    exact ⟨fun y _ _ g H => by rw [Pi.smul_apply, Pi.smul_apply, a _ _ _ _ H, map_smul], e, fun κ H g => by rw [Pi.smul_apply, Pi.smul_apply, b _ H]⟩
def rep : Representation ℂ (GLv v n) (space h τ τ') where
  toFun y := (LinearMap.funLeft ℂ _ (· * y)).restrict fun f ⟨a, e, b⟩ => ⟨fun p _ _ g H => (congrArg f (mul_assoc ..)).trans (a _ _ _ _ H),
    (e.exists_conj y).imp fun d c κ H g => (congrArg f (by group)).trans (b _ (c.2 κ H) (g * y))⟩
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (mul_one g))
  map_mul' y y' := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (mul_assoc g y y').symm)
theorem admissible : IsAdmissible (rep h τ τ') := by
  refine isAdmissible_iff.2 ⟨smooth_iff_level.2 fun f => f.2.2.imp fun e a κ H => Subtype.ext (funext (a κ H)), fun e => ?_⟩
  obtain ⟨S, a, b⟩ := exists_points h τ τ' e
  have k (f : fixedBy (rep h τ τ') (e.grp n)) : ∀ κ ∈ e.grp n, ∀ g, f.1.1 (g * κ) = f.1.1 g := fun κ H => congrFun (congrArg Subtype.val (f.2 κ H))
  refine FiniteDimensional.of_injective (LinearMap.pi fun s : S => (LinearMap.proj s.1 ∘ₗ (space h τ τ').subtype ∘ₗ (fixedBy (rep h τ τ') (e.grp n)).subtype).codRestrict
    (InducedSectionsHeredity.leviFixed τ τ' e) fun f => f.1.2.1.value (k f) (a _ s.2)) ((injective_iff_map_eq_zero _).2 fun f H => ?_)
  exact Subtype.ext (Subtype.ext (b _ f.1.2.1 (k f) fun s hs => congrArg Subtype.val (congrFun H ⟨s, hs⟩)))
theorem exists_induced : ∃ (I : Adm v n) (ℓ : _), I.Induced h τ τ' ℓ := by
  refine ⟨⟨space h τ τ', rep h τ τ', admissible h τ τ'⟩, LinearMap.proj 1 ∘ₗ (space h τ τ').subtype, ?_⟩
  have k : (fun x g => (LinearMap.proj 1 ∘ₗ (space h τ τ').subtype : _ →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V) (rep h τ τ' g x)) = Subtype.val := funext fun x => funext fun g => congrArg x.1 (one_mul g)
  refine Eq.mpr (congrArg (Set.BijOn · _ _) k) ⟨fun x _ => x.2, Subtype.val_injective.injOn, fun f H => ⟨⟨f, H⟩, trivial, rfl⟩⟩


variable {h τ τ'} {I I' : Adm v n} {ℓ : I.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V} {ℓ' : I'.V →ₗ[ℂ] σ.V ⊗[ℂ] σ'.V}
theorem frobenius (H : Ind I h τ τ' ℓ) (π : Adm v n) (l : π.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V) (J : ∀ g a b x, Blocks h g a b → l (π.ρ g x) = Adm.levi τ τ' a b (l x)) :
    ∃ f : π.ρ.IntertwiningMap I.ρ, ∀ x, ℓ (f x) = l x := by
  have k (x : π.V) : ∃ x', ∀ g, ℓ (I.ρ g x') = l (π.ρ g x) := have ⟨_, c⟩ := π.exists_level x
    H.exists_vector (fun y a b g d => by rw [rep_mul, J _ _ _ _ d]) fun κ d g => by rw [rep_mul, c κ d]
  choose f hf using k
  refine ⟨⟨⟨⟨f, fun a b => H.ext fun g => by simp [hf]⟩, fun a b => H.ext fun g => by simp [hf]⟩, fun y => LinearMap.ext fun x => H.ext fun g => ?_⟩, fun x => by simpa using hf x 1⟩
  change ℓ (I.ρ g (f (π.ρ y x))) = ℓ (I.ρ g (I.ρ y (f x)))
  rw [hf, ← rep_mul, ← rep_mul, hf]
theorem eq_zero_of_maximalCompact_values (H : Ind I h τ τ' ℓ) {x} (c : ∀ κ ∈ KO v n, ℓ (I.ρ κ x) = 0) : x = 0 := H.ext fun g => by
  obtain ⟨p, hp, κ, hκ, rfl⟩ := iwasawa_parab m g
  rw [map_zero, map_zero]
  exact (H.isAdmissibleParabolicEquivariant_functional_comp x).zero hp (c κ hκ)
theorem upper_fixes (H : Ind I h τ τ' ℓ) {u} (hu : u ∈ upper m) (x) : ℓ (I.ρ u x) = ℓ x := by rw [H.jacquet _ _ _ _ (blocks_one_one.2 hu), InducedSectionsHeredity.levi_one]; rfl
theorem onto_fixed (H : Ind I h τ τ' ℓ) {y} (hy : y ∈ InducedSectionsHeredity.leviFixed τ τ' e) : ∃ x ∈ I.fixed e, ℓ x = y :=
  have ⟨_, S⟩ := H.exists_ball hy; ⟨_, Adm.move_mem_fixed (swapUnit_mem_maximalCompact h) (H.fixed_ball S hy), by simpa [uni_zero] using S.value 0⟩
theorem tmul_mem {y y'} (hy : y ∈ τ.fixed e) (hy' : y' ∈ τ'.fixed e) : y ⊗ₜ y' ∈ InducedSectionsHeredity.leviFixed τ τ' e := InducedSectionsHeredity.leviFixed_eq τ τ' e ▸ ⟨⟨y, hy⟩ ⊗ₜ ⟨y', hy'⟩, rfl⟩
theorem nontrivial (H : Ind I h τ τ' ℓ) [Nontrivial τ.V] [Nontrivial τ'.V] : Nontrivial I.V :=
  have ⟨_, a⟩ := exists_ne (0 : τ.V); have ⟨_, b⟩ := exists_ne (0 : τ'.V); have := nontrivial_of_ne _ 0 (tmul_ne_zero a b); H.surjective.nontrivial
theorem map_levi (f : τ.ρ.IntertwiningMap σ.ρ) (f' : τ'.ρ.IntertwiningMap σ'.ρ) (a b y) :
    TensorProduct.map f.toLinearMap f'.toLinearMap (Adm.levi τ τ' a b y) = Adm.levi σ σ' a b (TensorProduct.map f.toLinearMap f'.toLinearMap y) := by
  induction y with
  | tmul x x' => 
    rw [InducedSectionsHeredity.levi_tmul, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul, InducedSectionsHeredity.levi_tmul]
    exact congrArg _ (congrArg₂ _ (f.isIntertwining _ _ a x) (f'.isIntertwining _ _ b x'))
  | add x x' i j => simp only [map_add, i, j]
theorem exists_map (H : Ind I h τ τ' ℓ) (H' : Ind I' h σ σ' ℓ') (φ : τ.V ⊗[ℂ] τ'.V →ₗ[ℂ] σ.V ⊗[ℂ] σ'.V) (hφ : ∀ a b y, φ (Adm.levi τ τ' a b y) = Adm.levi σ σ' a b (φ y)) :
    ∃ F : I.ρ.IntertwiningMap I'.ρ, (∀ g x, ℓ' (I'.ρ g (F x)) = φ (ℓ (I.ρ g x))) ∧ (Function.Injective φ → Function.Injective F) ∧ (Function.Surjective φ → Function.Surjective F) := by
  obtain ⟨F, hF⟩ := frobenius H' I (φ ∘ₗ ℓ) fun g a b x c => by rw [LinearMap.comp_apply, H.jacquet _ _ _ _ c, hφ]; rfl
  have k g x : ℓ' (I'.ρ g (F x)) = φ (ℓ (I.ρ g x)) := (congrArg ℓ' (F.isIntertwining _ _ g x).symm).trans (hF _)
  refine ⟨F, k, fun i x x' c => H.ext fun g => i (by rw [← k, ← k, c]), fun s => sub_eq_top.1 (H'.generate F.range fun e y hy x S => ?_)⟩
  obtain ⟨y₀, a, rfl⟩ := (map_fixedBy (σ := InducedSectionsHeredity.leviRep σ σ') (C := (e.sub m).prod (e.sub m')) (InducedSectionsHeredity.smooth_leviRep τ τ') ((e.compact m).prod (e.compact m')) φ (fun g => hφ g.1 g.2) s).ge hy
  obtain ⟨x₀, S₀⟩ := H.exists_ball a
  exact ⟨x₀, H'.section_unique ⟨fun g c => (k g _).trans (by rw [S₀.1 g c, map_zero]), fun w z c => (k _ _).trans (by rw [S₀.2 w z c, map_smul])⟩ S⟩
theorem into (H : Ind I h τ τ' ℓ) (H' : Ind I' h σ σ' ℓ') (a : τ.Into σ) (b : τ'.Into σ') : I.Into I' :=
  have ⟨f, i⟩ := a; have ⟨f', j⟩ := b; have ⟨F, _, c, _⟩ := exists_map H H' _ (map_levi f f'); ⟨F, c (TensorProduct.map_injective_of_flat_flat _ _ i j)⟩
theorem subquotient (H : Ind I h τ τ' ℓ) (H' : Ind I' h σ σ' ℓ') (a : τ.Subquotient σ) (b : τ'.Subquotient σ') : I.Subquotient I' := by
  obtain ⟨α, i, f, hi, hf⟩ := Adm.subquotient_iff.1 a
  obtain ⟨α', i', f', hi', hf'⟩ := Adm.subquotient_iff.1 b
  obtain ⟨A, l, c⟩ := exists_induced h α α'
  obtain ⟨F, d⟩ := into c H ⟨i, hi⟩ ⟨i', hi'⟩
  obtain ⟨F', -, -, d'⟩ := exists_map c H' _ (map_levi f f')
  exact Adm.subquotient_iff.2 ⟨A, F, F', d, d' (TensorProduct.map_surjective hf hf')⟩
theorem central (H : Ind I h τ τ' ℓ) {z : (kv v)ˣ} {c c' : ℂ} (a : ∀ y, τ.ρ (blockScalarDiagonal m z) y = c • y) (b : ∀ y, τ'.ρ (blockScalarDiagonal m' z) y = c' • y) (x) : I.ρ (blockScalarDiagonal n z) x = (c * c') • x := H.ext fun g => by
  subst h
  have s : sqrtDelta (blockScalarDiagonal m z : GLv v m) (blockScalarDiagonal m' z : GLv v m') = 1 := by
    rw [sqrtDelta, ← GeneralLinearGroup.val_det_apply, ← GeneralLinearGroup.val_det_apply, det_partialScalar le_rfl, det_partialScalar le_rfl]
    simp [← pow_mul, mul_comm]
  rw [← rep_mul, ← Pairs.scalarUnit_commute, rep_mul, H.jacquet _ _ _ _ (dia_eq_blockDiagonal_right rfl m' z ▸ blocks_bd rfl _ _), map_smul, map_smul]
  induction ℓ (I.ρ g x) with
  | tmul y y' => rw [InducedSectionsHeredity.levi_tmul, s, one_smul, a, b, TensorProduct.smul_tmul_smul]
  | add y y' i j => simp only [map_add, smul_add, i, j]

variable {S : Multiset (Σ d, Irr v d)}
theorem product_central (P : I.Product S) (z : (kv v)ˣ) : ∀ x, I.ρ (blockScalarDiagonal n z) x = (S.map fun ρ => ρ.2.central z).prod • x := by
  induction P with
  | leaf ρ _ => simpa using ρ.scalarMatrix_action_eq_central_smul z
  | node h J J₁ J₂ l S₁ S₂ H _ _ i j => simpa using central H i j
theorem product_pos (P : I.Product S) : 0 < n := by
  induction P with
  | leaf ρ _ => exact ρ.pos
  | node h J J₁ J₂ l S₁ S₂ H _ _ i j => omega
theorem product_nontrivial (P : I.Product S) : Nontrivial I.V := by
  induction P with
  | leaf ρ _ => exact ρ.nontrivial
  | node h J J₁ J₂ l S₁ S₂ H _ _ i j => exact nontrivial H
theorem product_shape (P : I.Product S) : S ≠ 0 ∧ (∀ ρ ∈ S, ρ.2.Supercuspidal) ∧ (S.map (·.1)).sum = n := by
  induction P with
  | leaf ρ a => simpa using a
  | node h J J₁ J₂ l S₁ S₂ H _ _ i j => exact ⟨by simp [i.1], fun ρ c => (Multiset.mem_add.1 c).elim (i.2.1 ρ) (j.2.1 ρ), by simp [i.2.2, j.2.2, h]⟩

end GeneralLinearForms.LocalBijection.InduceLc
