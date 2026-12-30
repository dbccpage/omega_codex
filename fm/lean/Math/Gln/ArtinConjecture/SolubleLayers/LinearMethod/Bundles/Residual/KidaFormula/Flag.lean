import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.MinorsKidaCongruence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs.LagrangianBlocks
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr.KidaFormula
open Charts Function Matrix Module
variable {ι α R O κ : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing O] [Field κ] [Algebra O κ] {X Y : ι ⊕ ι → Bool} {r : ℕ} {w w' : Pair ι κ}

def onForms (w : Pair ι κ) (X : ι ⊕ ι → Bool) (P : Matrix (ι ⊕ ι) (ι ⊕ ι) κ) : κ := ∑ a : ι ⊕ ι → ι ⊕ ι, (∏ j, P j (a j)) * tensor w X a

def gm (X : ι ⊕ ι → Bool) (F : Bool → Matrix (ι ⊕ ι) ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R := of fun j => big F (X j, j)

theorem onForms_pluck (F : Bool → Matrix _ ι κ) (P) : onForms (fun t => pluckerVector₂ (F t)) X P = (gm X fun t => P * F t).det := by
  have := (detRowAlternating (n := ι ⊕ ι) (R := κ)).toMultilinearMap.map_sum fun j k => P j k • big F (X j, k)
  simp only [MultilinearMap.map_smul_univ] at this
  simp only [onForms, tensor_pluck]
  exact this.symm.trans (congrArg det (Matrix.ext fun j i => by cases i <;> simp [gm, big, Matrix.mul_apply]))

theorem onForms_smul (c : Bool → κ) (w : Pair ι κ) (P) : onForms (fun t => c t • w t) X P = c true * c false * onForms w X P := by
  simp only [onForms, tensor, both, Finset.mul_sum, zsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem exists_perm (h : ∀ t, IsVec (w t)) (hX : Fits r X) (hY : Fits r Y) (a) : ∃ (b : _) (s : ℤˣ), tensor w Y b = (s : ℤ) * tensor w X a := by
  obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (ι ⊕ ι), X ∘ σ = Y := by
    have e := Fintype.equivOfCardEq (hY.trans hX.symm)
    exact ⟨e.extendSubtype, funext fun j => Bool.eq_iff_iff.2 ⟨not_imp_not.1 (e.extendSubtype_not_mem j), e.extendSubtype_mem j⟩⟩
  obtain ⟨c, F, -, -, -, e⟩ := exists_big h
  exact ⟨a ∘ σ, σ.sign, by rw [e, e, mul_left_comm]; exact congrArg _ (det_permute σ ((big F).submatrix (fun j => (X j, a j)) id))⟩

theorem tensor_dvd (h : ∀ t, IsVec (w t)) (E : ι ⊕ ι → ι ⊕ ι → κ) (m : ∀ j, E j ∈ flag w (X j)) :
    ∃ d, ∀ a, (of fun i j => if X i = X j then E j (a i) else 0).det = d * tensor w X a := by
  obtain ⟨c, F, c0, -, sp, e⟩ := exists_big h
  have : ∀ j, ∃ x, ∀ b k, X j ≤ b → (big F *ᵥ x) (b, k) = if b = X j then E j k else 0 := fun j => by
    have m := m j
    cases hj : X j <;> rw [hj, flag, sp, sp] at m
    · obtain ⟨⟨x, (a : F _ *ᵥ x = _)⟩, y, (b : F _ *ᵥ y = _)⟩ := m
      exact ⟨Sum.elim (-x) y, by simp [big_mulVec, mulVec_neg, a, b]⟩
    · obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1 m
      exact ⟨Sum.elim x y, by simp +decide [big_mulVec, ← e]⟩
  choose U hU using this
  refine ⟨(of U)ᵀ.det / c, fun a => ?_⟩
  rw [e, ← mul_assoc, div_mul_cancel₀ _ c0, mul_comm, pluckerVector₂, ← det_mul,
    twoBlockTriangular_det' _ (X · = true) fun i x j y => by exact if_neg fun e => y (e.symm.trans x),
    twoBlockTriangular_det' (_ * (of U)ᵀ) (X · = true) fun i x j y => by exact (hU j (X i) (a i) (by simp [x])).trans (if_neg fun e => y (e.symm.trans x))]
  congr 2 <;> ext i j <;> exact (hU j (X i) (a i) (by simp [i.2, j.2])).symm

theorem proportional (h : ∀ t, IsVec (w t)) (h' : ∀ t, IsVec (w' t)) (hr : finrank κ (flag w true) = Fintype.card ι + r)
    (le : ∀ b, flag w b ≤ flag w' b) (hX : Fits r X) : ∃ c, ∀ a, tensor w X a = c * tensor w' X a := by
  obtain ⟨a, ha⟩ : ∃ a, tensor w X a ≠ 0 := by
    obtain ⟨Y, a, hY, n⟩ := exists_tensor_ne_zero h hr
    exact (exists_perm h hY hX a).imp fun _ ⟨s, e⟩ => e.trans_ne (mul_ne_zero (s.isUnit.map (Int.castRingHom κ)).ne_zero n)
  have m := fun j => (flag_eq_cut h hr.le hX ha _).ge ((alt_tensor h X).col_mem a j)
  obtain ⟨d, e⟩ := tensor_dvd h _ m
  obtain ⟨d', e'⟩ := tensor_dvd h' _ fun j => le _ (m j)
  have d0 : d ≠ 0 := left_ne_zero_of_mul <| (e a).symm.trans_ne <| (congrArg det (a₂ := diagonal fun _ => tensor w X a) (by
    ext i j
    obtain rfl | n := eq_or_ne i j; · simp
    simpa [n] using fun x => alt_tensor h X (update a j (a i)) i j n x (by simp [n]))).trans_ne (by simp [ha])
  exact ⟨d⁻¹ * d', fun a => by rw [mul_assoc, ← e', e, inv_mul_cancel_left₀ d0]⟩

variable (O) in
structure IsPrimitiveTensor (T : α → κ) : Prop where
  int : ∀ a, T a ∈ (algebraMap O κ).range
  unit : ∃ (a : α) (u : Oˣ), T a = algebraMap O κ u

theorem IsPrimitiveTensor.perm (k : IsPrimitiveTensor O (tensor w X)) (h : ∀ t, IsVec (w t)) (hX : Fits r X) (hY : Fits r Y) : IsPrimitiveTensor O (tensor w Y) := by
  obtain ⟨i, a, u, e⟩ := k
  refine ⟨fun a => ?_, (exists_perm h hX hY a).imp fun _ ⟨s, k⟩ => ⟨s.map (Int.castRingHom O).toMonoidHom * u, by simp [k, e]⟩⟩
  obtain ⟨b, s, e⟩ := exists_perm h hY hX a
  obtain rfl | rfl := Int.units_eq_one_or s <;> simpa [e, -RingHom.mem_range] using i b

theorem IsPrimitiveTensor.forms {v : Bool → Pair ι κ} (h : ∀ b, IsPrimitiveTensor O (tensor (v b) X)) (m : ℕ) :
    IsPrimitiveTensor O fun P : Bool → Matrix _ _ O => (∏ b, onForms (v b) X ((P b).map (algebraMap O κ))) ^ m := by
  choose a u e using fun b => (h b).unit
  refine ⟨fun P => pow_mem (prod_mem fun b _ => sum_mem fun a _ => mul_mem (prod_mem fun j _ => (algebraMap O κ).mem_range_self (P b j (a j))) ((h b).int a)) m,
    fun b => of fun j k => if a b j = k then 1 else 0, (∏ b, u b) ^ m, ?_⟩
  simp only [onForms, map_apply, of_apply, apply_ite (algebraMap O κ), _root_.map_one, _root_.map_zero, Fintype.prod_boole, ← funext_iff]
  simp [e]

theorem IsPrimitiveTensor.ratio {T T' : α → κ} (h : IsPrimitiveTensor O T) (h' : IsPrimitiveTensor O T') (inj : Injective (algebraMap O κ)) {c} (e : ∀ a, T a = c * T' a) :
    ∃ u : Oˣ, c = algebraMap O κ u := by
  obtain ⟨i, a, u, ea⟩ := h
  obtain ⟨i', a', u', ea'⟩ := h'
  obtain ⟨c, rfl⟩ : c ∈ (algebraMap O κ).range := by
    have := mul_mem (i a') (RingHom.mem_range_self _ u'⁻¹.1)
    rwa [e, ea', mul_assoc, ← _root_.map_mul, u'.mul_inv, _root_.map_one, mul_one] at this
  obtain ⟨d, hd⟩ := i' a
  rw [e, ← hd, ← _root_.map_mul] at ea
  exact ⟨(isUnit_of_dvd_unit ⟨d, (inj ea).symm⟩ u.isUnit).unit, rfl⟩

variable (κ) in
abbrev fib (L : Bool → Matrix (ι ⊕ ι) ι O) : Pair ι κ := fun t => pluckerVector₂ ((L t).map (algebraMap O κ))

theorem over_apply (L : Bool → Matrix (ι ⊕ ι) ι O) (t a) : fib κ L t a = algebraMap O κ (pluckerVector₂ (L t) a) := (RingHom.map_det _ _).symm

def Cross (r : ℕ) (L : Bool → Matrix (ι ⊕ ι) ι O) : Prop :=
  ∀ (k : Type) [Field k] [Algebra O k], (∀ t, IsVec (fib k L t)) ∧ finrank k (flag (fib k L) true) = Fintype.card ι + r

theorem tensor_over (L : Bool → Matrix (ι ⊕ ι) ι O) (a) : tensor (fib κ L) X a = algebraMap O κ (pluckerVector₂ (big L) fun j => (X j, a j)) := by
  rw [tensor_pluck, pluckerVector₂, pluckerVector₂, RingHom.map_det]
  congr 1; ext j (i | i) <;> simp [big, apply_ite (algebraMap O κ)]

theorem Cross.pr [IsLocalRing O] {L : Bool → Matrix (ι ⊕ ι) ι O} (h : Cross r L) (hX : Fits r X) : IsPrimitiveTensor O (tensor (fib κ L) X) := by
  obtain ⟨Y, a, hY, n⟩ := (h (IsLocalRing.ResidueField O)).elim fun a b => exists_tensor_ne_zero a b
  rw [tensor_over] at n
  exact IsPrimitiveTensor.perm ⟨fun a => ⟨_, (tensor_over L a).symm⟩, a, ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 n).unit, tensor_over L a⟩ (h κ).1 hY hX

end ArtinSoluble.L.LagrangianBundles.Tr.KidaFormula
