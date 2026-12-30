import Gln.ArtinConjecture.AllFields.Lifts.IwasawaQuotients.Coordinates
import Gln.ArtinConjecture.AllFields.Lifts.IwasawaQuotients.JordanBlocks
import Gln.ArtinConjecture.AllFields.Lifts.ChangeOfLevelDefs
noncomputable section
namespace ArtinAllFields.GaloisLifts.Cut
open ArtinSoluble Iwasawa IsLocalRing Module Function
variable {p : ℕ} [Fact p.Prime] {α κ Γ : Type} [Field κ] [CharP κ p] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

theorem exists_lift_char (η : Γ → ZMod p) (h : ∀ s t, η (s * t) = η s + η t) (z : ∀ t, IsOfFinOrder t → η t = 0) :
    ∃ f : Γ → ℤ_[p], (∀ s t, f (s * t) = f s + f t) ∧ ∀ t, PadicInt.toZMod (f t) = η t := by
  obtain ⟨d, q, s, qs, k⟩ := IsFiniteZpModule.exists_torus (p := p) Γ
  let φ : (Fin d → ℤ_[p]) →+ ZMod p := .mk' (fun v => η (s (.ofAdd v))) (by simp [h])
  have e (t) : η t = φ (q t).toAdd := by simpa [z (t / s (q t)) ((k _).2 (by simp [qs])), φ] using h (t / s (q t)) (s (q t))
  have l (ψ : ℤ_[p] →+ ZMod p) (x) : PadicInt.toZMod x * ψ 1 = ψ x := by
    obtain ⟨a, -, m⟩ := PadicInt.exists_mem_range x
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at m
    obtain ⟨y, m⟩ := m
    rw [show x = p • y + a • 1 by simp [← m]]
    simp only [map_add, map_nsmul]; simp
  refine ⟨fun t => ∑ i, (q t).toAdd i * (φ (Pi.single i 1)).val, by simp [add_mul, Finset.sum_add_distrib], fun t => ?_⟩
  conv_rhs => rw [e, ← Finset.univ_sum_single (q t).toAdd]
  simp only [map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val]
  exact Finset.sum_congr rfl fun i _ => l (φ.comp (.single (fun _ => ℤ_[p]) i)) _

theorem isFreeFamily [Fintype α] {u : α → Γ}
    (h : ∀ φ : α → κ, ∃ η : Γ → κ, (∀ s t, η (s * t) = η s + η t) ∧ (∀ t, IsOfFinOrder t → η t = 0) ∧ ∀ i, η (u i) = φ i) : IsFreeFamily p u := by
  classical
  let _ := ZMod.algebra κ p
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one (ZMod p) (one_ne_zero (α := κ))
  choose η a z e using fun i => h (Pi.single i 1)
  choose f fa fe using fun i => exists_lift_char (fun t => ℓ (η i t)) (by simp [a]) fun t o => by simp [z i t o]
  let A : Matrix α α ℤ_[p] := .of fun i j => f i (u j)
  have one : PadicInt.toZMod.mapMatrix A = 1 := by ext i j; simp [A, fe, e, Pi.single_apply, Matrix.one_apply, apply_ite ℓ, hℓ, eq_comm]
  have un : IsUnit A.det := by rw [← notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, RingHom.map_det, one]; simp
  have k := congrFun₂ (A.nonsing_inv_mul un)
  exact fun i => ⟨⟨.mk' (fun t => .ofAdd (∑ j, A⁻¹ i j * f j t)) fun s t => by simp only [fa, mul_add, Finset.sum_add_distrib]; rfl, IsFiniteZpModule.continuous _⟩,
    (k i i).trans (Matrix.one_apply_eq i), fun j n => (k i j).trans (Matrix.one_apply_ne' n)⟩

variable [PerfectRing κ p] [IsCoef p (WittVector p κ)] {I J : Ideal (Stalk p κ Γ)} {X Y : Set Γ} {η : Γ → κ}

def rs : Stalk p κ Γ →+* κ := WittVector.constantCoeff.comp (aug _ Γ).toRingHom

@[simp] theorem stalkResidue_algebraMap (w) : rs (algebraMap _ (Stalk p κ Γ) w) = WittVector.constantCoeff (p := p) w := by simp [rs]
@[simp] theorem stalkResidue_of (t) : rs (of _ t : Stalk p κ Γ) = 1 := by simp [rs]
theorem stalkResidue_eq_zero_iff {x : Stalk p κ Γ} : rs x = 0 ↔ x ∈ maximalIdeal _ :=
  SetLike.ext_iff.1 (ker_eq_maximalIdeal rs ((WittVector.constantCoeff_surjective p).forall.2 fun w => ⟨_, stalkResidue_algebraMap w⟩)) x

def IsDer (I : Ideal (Stalk p κ Γ)) (η : Γ → κ) : Prop := ∃ d : Stalk p κ Γ →+ κ,
  (∀ x y, d (x * y) = rs x * d y + d x * rs y) ∧ (∀ x ∈ I, d x = 0) ∧ (∀ w : WittVector p κ, d (algebraMap _ _ w) = 0) ∧ ∀ t, d (of _ t) = η t

theorem IsDer.mul (h : IsDer I η) (s t) : η (s * t) = η s + η t := by obtain ⟨d, l, -, -, e⟩ := h; simp [← e, l, add_comm]
theorem IsDer.div (h : IsDer I η) (s t) : η (s / t) = η s - η t := by rw [eq_sub_iff_add_eq, ← h.mul, div_mul_cancel]

theorem IsDer.exists_hom (h : IsDer I η) : ∃ f : Stalk p κ Γ →+* DualNumber κ, (I ≠ ⊤ → I ≤ RingHom.ker f) ∧
    (∀ w, f (algebraMap _ _ w) = .inl (WittVector.constantCoeff (p := p) w)) ∧ ∀ t, f (of _ t) = 1 + .inr (η t) := by
  obtain ⟨d, l, i, w, e⟩ := h
  have o : d 1 = 0 := by simpa using w 1
  exact ⟨⟨⟨⟨fun x => .inl (rs x) + .inr (d x), by simp [o]⟩, fun x y => by ext <;> simp [l]⟩, by simp, fun x y => by ext <;> simp⟩,
    fun n x m => by simp [i x m, stalkResidue_eq_zero_iff.2 (le_maximalIdeal n m)], by simp [w], by simp [e]⟩

theorem mem_tan : η ∈ tan I X ↔ IsDer I η ∧ ∀ t ∈ X, η t = 0 := by
  refine ⟨fun h => ?_, fun ⟨h, z⟩ => ?_⟩
  · refine ⟨?_, (Submodule.span_le (p := van κ X)).2 (fun _ h => h.1) h⟩
    induction h using Submodule.span_induction with
    | mem η h =>
      obtain ⟨-, f, i, w, e⟩ := h
      have : rs = (TrivSqZeroExt.fstHom κ κ κ).toRingHom.comp f := ringHom_ext' ⊥ (by simp) (by simp) (by simp [w]) (by simp [e])
      exact ⟨.mk' (fun x => (f x).snd) (by simp), by simp [this], fun x m => by simp [show f x = 0 from i m], by simp [w], by simp [e]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨d, l, i, w, e⟩ := a
      obtain ⟨d', l', i', w', e'⟩ := b
      exact ⟨d + d', fun x y => by simp [l, l']; ring, fun x m => by simp [i x m, i' x m], by simp [w, w', e, e']⟩
    | smul c _ _ a =>
      obtain ⟨d, l, i, w, e⟩ := a
      exact ⟨c • d, fun x y => by simp [l]; ring, fun x m => by simp [i x m], by simp [w, e]⟩
  · obtain rfl | n := eq_or_ne I ⊤
    · obtain ⟨d, -, i, -, e⟩ := h
      exact (funext fun t => (i _ trivial).symm.trans (e t) : 0 = η) ▸ zero_mem _
    · exact Submodule.subset_span ⟨z, h.exists_hom.imp fun f k => ⟨k.1 n, k.2⟩⟩

theorem tan_union : tan I (X ∪ Y) = tan I X ⊓ van κ Y := by ext; simp [mem_tan, mem_van, or_imp, forall_and, and_assoc]

theorem tan_anti (h : I ≤ J ⊔ Ideal.span {↑p}) : tan J X ≤ tan I X := Submodule.span_mono fun _ ⟨z, f, i, w, e⟩ =>
  ⟨z, f, h.trans (sup_le i ((Ideal.span_singleton_le_iff_mem _).2 (by have := w p; rwa [map_natCast (algebraMap _ _),
    map_natCast WittVector.constantCoeff, CharP.cast_eq_zero κ] at this))), w, e⟩

instance : Module.Finite κ (tan I X) := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (p := p) (G := Γ)
  refine .of_injective ((LinearMap.funLeft κ κ (Subtype.val : s → Γ)).domRestrict _) ((injective_iff_map_eq_zero _).2 fun η z => ?_)
  obtain ⟨f, -, -, e⟩ := (mem_tan.1 η.2).1.exists_hom
  have k (t) : t ∈ ones (RingHom.ker f) ↔ η.1 t = 0 := by simp [mem_ones, e, TrivSqZeroExt.ext_iff]
  exact Subtype.ext <| funext fun t => (k t).1 <|
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun t m => (k t).2 (congrFun z ⟨t, m⟩)) (isClosed_ones _ p) (hs t)

theorem gen_of_tan (h : ∀ η, IsDer I η → (∀ t ∈ X, η t = 0) → ∀ t, η t = 0) : Gen p I X := by
  intro J le hp hX
  suffices H : ∀ K, J ≤ K → maximalIdeal _ * maximalIdeal _ ≤ K → ∀ t, t ∈ ones K from fun t => mem_ones.2 <|
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _)
      (max_le (Ideal.mem_sup_left hp) (H _ le_sup_left le_sup_right)) (Tr.IwasawaLayers.of_mem_max t)
  intro K hK sq t
  obtain ⟨B, _, π, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (π : Stalk p κ Γ →+* B), RingHom.ker π = K := ⟨_, _, _, K.mk_ker⟩
  obtain ⟨_, e⟩ : ∃ _ : Algebra κ B, ∀ w, algebraMap κ B (WittVector.constantCoeff (p := p) w) = π (algebraMap _ _ w) :=
    ⟨(RingHom.liftOfSurjective _ (WittVector.constantCoeff_surjective p) ⟨π.comp (algebraMap _ _), by
      simpa [WittVector.ker_constantCoeff] using hK hp⟩).toAlgebra, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  have m (x : Stalk p κ Γ) : ∃ y ∈ maximalIdeal _, π y = π x - algebraMap κ B (rs x) :=
    ⟨x - algebraMap _ _ (aug _ Γ x), by simp [Iwasawa.isUnit_iff], by rw [map_sub, ← e]; rfl⟩
  choose y hy ey using m
  have k (t) : t ∈ ones (RingHom.ker π) ↔ π (of _ t) - 1 = 0 := by simp [mem_ones]
  rw [k]
  obtain _ | _ := subsingleton_or_nontrivial B
  · exact Subsingleton.elim _ _
  refine (forall_dual_apply_eq_zero_iff κ _).1 fun ℓ => h (fun t => ℓ (π (of _ t) - 1))
    ⟨.mk' (fun x => ℓ (π x - algebraMap κ B (rs x))) fun _ _ => by simp; ring, fun a b => ?_, fun x m => ?_, fun w => ?_, by simp⟩
    (fun t m => by rw [(k t).1 (ones_mono hK (hX t m)), map_zero]) t
  · have : π (y a * y b) = 0 := sq (Ideal.mul_mem_mul (hy a) (hy b))
    rw [map_mul, ey, ey] at this
    simp only [AddMonoidHom.mk'_apply]
    rw [mul_comm _ (rs b), ← smul_eq_mul (rs a), ← smul_eq_mul (rs b), ← map_smul, ← map_smul, ← map_add]
    exact congrArg ℓ (by simp only [Algebra.smul_def, map_mul]; linear_combination this)
  · simp [show π x = 0 from hK (le m), stalkResidue_eq_zero_iff.2 (le_maximalIdeal (RingHom.ker_ne_top π) (hK (le m)))]
  · rw [AddMonoidHom.mk'_apply, stalkResidue_algebraMap, e, sub_self, map_zero]

theorem exists_gen {d : ℕ} (h : finrank κ (tan I X) ≤ d) : ∃ y : Fin d → Γ, Gen p I (X ∪ .range y) :=
  (exists_fin_subfamily_of_equations _ id h).imp fun _ k => gen_of_tan fun η D z => k η (mem_tan.2 ⟨D, fun t m => z t (.inl m)⟩) fun i => z _ (.inr ⟨i, rfl⟩)

theorem le_finrank {N : ℕ} (dim : ringKrullDim (_ ⧸ I) = (N + 1 : ℕ)) : N ≤ finrank κ (tan I (CommGroup.torsion Γ)) := by
  obtain ⟨y, h⟩ := exists_gen (I := I) (X := CommGroup.torsion Γ) le_rfl
  simpa using Nat.cast_le.1 (dim.ge.trans h.dim_le)

theorem exists_pres [Fintype α] [DecidableEq α] {Z} (fl : FlatOver I Z) (u : α → Γ) {d : ℕ} (dim : ringKrullDim (_ ⧸ I) = (Fintype.card α + d + 1 : ℕ))
    (h : finrank κ (tan I (CommGroup.torsion Γ ∪ .range u)) ≤ d) :
    IsFreeFamily p u ∧ ∃ y : Fin d → Γ, Pres p I (emb p (Sum.elim u y)) (quo p _ Z) := by
  refine ⟨isFreeFamily fun φ : α → κ => ?_, (exists_gen h).imp fun y k =>
    Gen.pres (by rwa [Set.Sum.elim_range, ← Set.union_assoc]) fl (by rwa [Fintype.card_sum, Fintype.card_fin])⟩
  have := le_finrank dim
  have := rank_null (tan I (CommGroup.torsion Γ)) (.funLeft κ κ u)
  rw [tan_union, van_range] at h
  have : (tan I (CommGroup.torsion Γ)).map (.funLeft κ κ u) = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top, finrank_pi]; omega)
  obtain ⟨η, m, e⟩ := this.ge (x := φ) trivial
  exact ⟨η, (mem_tan.1 m).1.mul, (mem_tan.1 m).2, congrFun e⟩

end ArtinAllFields.GaloisLifts.Cut
