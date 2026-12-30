import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Conditions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.CommutatorValues
open Matrix Filter Module
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineAscent
open Tate Lines D D.Cond
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T Z : Set (Place p)} {A R k ν σ ι : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Field k]
  [CharZero k] [Algebra A k] [Fintype ν] [DecidableEq ν] [Fintype σ] {v : σ → Place p} {l e : ν → k} {q o : Marked p} {I : Finset (Marked p)}
  {𝒞 : Set (Marked p)} {z γ : K.toSubgroup} {ζ : k}

def val (l : ν → R) (g : 𝔾 p) : (K.toSubgroup → ν → R) →ₗ[R] R := dotProductBilin R R l ∘ₗ .proj (inK K.toSubgroup g)

theorem val_apply (l : ν → R) (g) (h : K.toSubgroup → ν → R) : val l g h = l ⬝ᵥ h (inK _ g) := rfl

theorem tate_scalar [Algebra A R] {ρ : MatRep K.toSubgroup ν R} {a b : R} (hz : ρ z = a • 1) (e : eps p z = 1) (o : b * a = 1) :
    ρ.tate A z = b • 1 := by
  have := congrArg (b • ·) (inv_mul ρ z)
  simp only [hz, Matrix.mul_smul, mul_one, smul_smul, o, one_smul] at this
  simp [MatRep.tate_apply, epsChar_eq_one e, this]

def shift (q : Marked p) (n : ℕ) : Marked p := ⟨q.w, q.τ, q.τ ^ n * q.φ⟩

theorem lev_shift (n) : lev K S (insert (shift q n) I) = lev K S (insert q I) := by
  simp only [lev, primes, Set.iUnion_subtype, Finset.set_biUnion_insert]; rfl

variable (K 𝒞 I) in
def IsDistinctLineSubset : Prop := ↑I ⊆ 𝒞 ∧ Distinct K I
variable (𝒞 I q) in
def New : Prop := q ∈ 𝒞 ∧ ∀ a ∈ I, a.w.char ≠ q.w.char

theorem New.not_mem (n : New q I 𝒞) : q ∉ I := fun h => n.2 q h rfl

theorem IsDistinctLineSubset.insert (h : IsDistinctLineSubset K I 𝒞) (n : New q I 𝒞) : IsDistinctLineSubset K (insert q I) 𝒞 :=
  ⟨by simpa using Set.insert_subset n.1 h.1, by simpa using h.2.union (.singleton q) (by simpa using n.2)⟩

theorem eval_ne {P : Polynomial k} (h : P ≠ 0) : ∀ᶠ n : ℕ in cofinite, P.eval (n : k) ≠ 0 :=
  Nat.cast_injective.tendsto_cofinite.eventually (Polynomial.finite_setOf_isRoot h).eventually_cofinite_notMem

theorem add_ne (a : k) : ∀ᶠ n : ℕ in cofinite, n + a ≠ 0 := (eval_ne (Polynomial.X_add_C_ne_zero a)).mono (by simp)

open Polynomial in
theorem frac_ne (a b g a' b' g' : k) : ∀ᶠ n : ℕ in cofinite, a - b / (n + g) = a' - b' / (n + g') → a = a' ∧ b = b' := by
  by_cases h : monomial 2 (a - a') + monomial 1 ((a - a') * (g + g') - (b - b')) + monomial 0 ((a - a') * g * g' - b * g' + b' * g) = 0
  · have x := congrArg (coeff · 2) h
    have y := congrArg (coeff · 1) h
    simp only [coeff_add, coeff_monomial] at x y
    obtain rfl : a = a' := by simpa [sub_eq_zero] using x
    exact .of_forall fun _ _ => ⟨rfl, Eq.symm (by simpa [sub_eq_zero] using y)⟩
  filter_upwards [eval_ne h, add_ne g, add_ne g'] with n x y y' e
  refine (x ?_).elim
  simp only [eval_add, eval_monomial]
  field_simp at e
  linear_combination e

structure Rich (A : Type) [CommRing A] [Algebra A k] (ρ : MatRep K.toSubgroup ν k) (S Z : Set (Place p))
    (L : Submodule k (∀ i, Loc K.toSubgroup (v i) → ν → k)) (𝒞 : Set (Marked p)) (z γ : K.toSubgroup) (ζ : k) (l e : ν → k) : Prop where
  reg : IsRegular A ρ S Z L
  nonempty : Z.Nonempty
  line : ∀ q ∈ 𝒞, Cond.IsLine ρ S q l e
  shift : ∀ q ∈ 𝒞, ∀ n, shift q n ∈ 𝒞
  frequentlyMem : ∀ η ∈ core z, ∃ᶠ q in near K (η * γ : K.toSubgroup), q ∈ 𝒞
  scalar : ρ z = ζ • 1
  eps : eps p z = 1
  ne : ζ ≠ ζ⁻¹
  spans : Submodule.span k (.range ρ) = ⊤

section One
variable {ρ ρ' : MatRep K.toSubgroup ν k} {L L' : Submodule k (∀ i, Loc K.toSubgroup (v i) → ν → k)} {h b h' b' : K.toSubgroup → ν → k}

abbrev Acyc (A : Type) [CommRing A] [Algebra A k] (ρ : MatRep K.toSubgroup ν k) (S : Set (Place p))
    (L : Submodule k (∀ i, Loc K.toSubgroup (v i) → ν → k)) (l : ν → k) (I : Finset (Marked p)) : Prop :=
  SelmerCocycles₂ A ρ S L (fun _ => l) I ≤ LinearMap.range (cobd ρ.lin)

theorem mem_Sel_iff : h ∈ SelmerCocycles₂ A ρ S L (fun _ => l) I ↔ h ∈ Y A ρ S L I ∧ ∀ q ∈ I, val l q.φ h = 0 := and_congr_right' co_self_eq_zero

theorem Y_shift (n) : Y A ρ S L (insert (shift q n) I) = Y A ρ S L (insert q I) := by rw [Y, lev_shift]

namespace Rich
variable (r : Rich A ρ S Z L 𝒞 z γ ζ l e)
include r

theorem lines (ok : IsDistinctLineSubset K I 𝒞) : AreLines ρ S (fun _ => l) (fun _ => e) I := ⟨fun q h => r.line q (ok.1 h), ok.2⟩

theorem exists_new (I) : ∃ q, New q I 𝒞 := ((r.frequentlyMem 1 (one_mem _)).and_eventually (near_le_fresh (fresh_ne I))).exists

theorem one : l ⬝ᵥ e = 1 := let ⟨q, n⟩ := r.exists_new ∅; (r.line q n.1).one

theorem new_shift (n : New q I 𝒞) (m) : New (CrystallineAscent.shift q m) I 𝒞 := ⟨r.shift q n.1 m, n.2⟩

theorem val_shift (m : q ∈ 𝒞) (c : h ∈ ρ.cocycles A T) (n : ℕ) : val l (CrystallineAscent.shift q n).φ h = n * val l q.τ h + val l q.φ h := by
  have d := (r.line q m).std.1
  rw [show (CrystallineAscent.shift q n).φ = (inK K.toSubgroup q.τ ^ n * inK K.toSubgroup q.φ : K.toSubgroup) by simp [CrystallineAscent.shift, coe_τ d, coe_φ d]]
  simp only [val_apply, inK_coe]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, c.mul, MatRep.lin_apply, (r.line q m).ρ_τ r.reg.rep]; simp [ih]; ring

theorem two (r' : Rich A ρ' S Z L' 𝒞 z γ ζ l e) (hh : h ∈ ρ.cocycles A T) (hb : b ∈ (ρ.tate A).cocycles A T) (hh' : h' ∈ ρ'.cocycles A T)
    (hb' : b' ∈ (ρ'.tate A).cocycles A T) (ne : b ∉ Cob (ρ.tate A))
    (eq : ∀ q, New q I 𝒞 → val l q.φ h * val e q.φ b = val l q.φ h' * val e q.φ b') : ∃ a : k, ∀ η ∈ core z, l ⬝ᵥ h η = l ⬝ᵥ (a • h') η := by
  have o : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ fun e => r.ne (by simp [e])
  have t := tate_scalar (A := A) r.scalar r.eps o
  obtain ⟨y, hy, ne⟩ : ∃ y ∈ core z, e ⬝ᵥ b y ≠ 0 := by
    contrapose! ne
    refine sees t (Ne.isUnit fun e => r.ne (by simp_all [sub_eq_zero])) (fun v h => left_zero r.spans r.one v fun g => ?_) hb.mul ne
    have := h g⁻¹
    rwa [MatRep.tate_apply, inv_inv, smul_mulVec, dotProduct_smul, (Units.isUnit _).smul_eq_zero, mulVec_transpose, dotProduct_comm,
      ← dotProduct_mulVec] at this
  refine ⟨e ⬝ᵥ b' y / e ⬝ᵥ b y, fun x hx => ?_⟩
  have := polar (ι := Bool) (F := fun i η => l ⬝ᵥ cond i h (-h') (η * γ)) (f := fun i η => l ⬝ᵥ cond i h (-h') η)
    (B := fun i η => e ⬝ᵥ cond i b b' (η * γ)) (b := fun i η => e ⬝ᵥ cond i b b' η)
    (Bool.forall_bool.2 ⟨aff (ρ := ρ') (neg_mem hh').mul (.id _) r'.scalar l γ, aff (ρ := ρ) hh.mul (.id _) r.scalar l γ⟩)
    (Bool.forall_bool.2 ⟨aff (ρ := ρ'.tate A) hb'.mul (.id _) (tate_scalar r'.scalar r.eps o) e γ, aff (ρ := ρ.tate A) hb.mul (.id _) t e γ⟩)
    (sub_ne_zero.2 r.ne).isUnit (fun η m => by
      have s {h : K.toSubgroup → ν → k} (c : IsCont A h) := Steady.near (eventually_eq_of_isCont c) (η * γ)
      obtain ⟨q, m, n, e1, e2, e3, e4⟩ := ((r.frequentlyMem η m).and_eventually (((fresh_ne I).filter_mono near_le_fresh).and
        ((s hh.cont).and ((s hb.cont).and ((s hh'.cont).and (s hb'.cont)))))).exists
      simpa [val_apply, e1, e2, e3, e4, add_neg_eq_zero] using eq q ⟨m, n⟩) hx hy
  simp at this ⊢
  field_simp
  linear_combination this

theorem cob (hh : h ∈ ρ.cocycles A T) (hb : b ∈ (ρ.tate A).cocycles A T) (ne : b ∉ Cob (ρ.tate A))
    (eq : ∀ q, New q I 𝒞 → val l q.φ h * val e q.φ b = 0) : h ∈ LinearMap.range (cobd ρ.lin) :=
  Bundle.mem_range_iff.2 (sees r.scalar (Ne.isUnit fun e => r.ne (by simp [sub_eq_zero.1 e])) (right_zero r.spans r.one) hh.mul
    (by simpa using r.two (I := I) r hh hb (zero_mem _) (zero_mem _) ne (by simpa using eq)))

variable (ok : IsDistinctLineSubset K I 𝒞)
include ok

theorem val_τ (n : New q I 𝒞) (hh : h ∈ ρ'.cocycles A (lev K S I)) (l) : val l q.τ h = 0 := by
  rw [val_apply, hh.unr _ ((r.lines (ok.insert n)).τ_mem (I.subset_insert q) (I.mem_insert_self q) n.not_mem), dotProduct_zero]

theorem recip (n : New q I 𝒞) (hh : h ∈ Y A ρ S L (insert q I)) (f : ∀ a ∈ I, val l a.φ h = 0)
    (hb : b ∈ (ρ.tate A).selmerCocyclesTrivialOn A (lev K S I) (S \ Z)) :
    pr A (locs v h) b + (val l q.τ h * val e q.φ b + ∑ a ∈ I, val l a.τ h * val e a.φ b) = 0 := by
  have := r.reg.recip (r.lines (ok.insert n)) hh.1 ⟨MatRep.cocycles_mono (lev_mono (I.subset_insert q)) hb.1, hb.2⟩
  simpa +contextual only [I.sum_insert n.not_mem, atLine, ← val_apply, f, r.val_τ ok n hb.1, mul_zero, zero_mul, sub_zero] using this

theorem lower (n : New q I 𝒞) (hh : h ∈ Y A ρ S L (insert q I)) (f : ∀ a ∈ I, val l a.φ h = 0) (s : val l q.τ h = 0) :
    h ∈ SelmerCocycles₂ A ρ S L (fun _ => l) I := (r.lines (ok.insert n)).mem_Sel r.reg.rep (I.subset_insert q) hh (funext fun ⟨a, m⟩ => by
  rw [co_apply]; split_ifs with x
  · exact f a x
  · obtain rfl := Finset.eq_of_mem_insert_of_notMem m x; exact s)

theorem green (n : New q I 𝒞) (a : Acyc A ρ S L l I) : ∃ h ∈ Y A ρ S L (insert q I), (∀ a ∈ I, val l a.φ h = 0) ∧ val l q.τ h = 1 := by
  obtain ⟨h, c, x, hx, e, f⟩ := (r.reg.acyclic (r.lines (ok.insert n)) (I.subset_insert q) a).1 0 fun a => if a.1 ∈ I then 0 else 1
  refine ⟨h, ⟨c, (L.add_mem_iff_left hx).1 ((show locs v h + x = 0 from funext e) ▸ zero_mem _)⟩, fun a m => ?_, ?_⟩
  · simpa [co_apply, m, val_apply] using congrFun f ⟨a, I.subset_insert q m⟩
  · simpa [co_apply, n.not_mem, val_apply] using congrFun f ⟨q, I.mem_insert_self q⟩

theorem keep (n : New q I 𝒞) (a : Acyc A ρ S L l I) : ∀ᶠ m in cofinite, Acyc A ρ S L l (insert (CrystallineAscent.shift q m) I) := by
  obtain ⟨g, y, f, s⟩ := r.green ok n a
  refine (add_ne (val l q.φ g)).mono fun m ne h hh => ?_
  rw [mem_Sel_iff, Y_shift, Finset.forall_mem_insert] at hh
  obtain ⟨y', e, f'⟩ := hh
  have := (mem_Sel_iff.1 (r.reg.cobd_le (r.lines (ok.insert n)) (a (r.lower ok n (sub_mem y' (Submodule.smul_mem _ (val l q.τ h) y))
    (by simp +contextual [f, f']) (by simp [s]))))).2 q (by simp)
  rw [r.val_shift n.1 y'.1] at e
  rw [map_sub, map_smul, smul_eq_mul] at this
  exact a (r.lower ok n y' f' (mul_left_cancel₀ ne (by linear_combination e - this)))

theorem drop (a : ¬ Acyc A ρ S L l I) : ∃ q, New q I 𝒞 ∧
    ∀ m, finrank k (SelmerCocycles₂ A ρ S L (fun _ => l) (insert (CrystallineAscent.shift q m) I)) < finrank k (SelmerCocycles₂ A ρ S L (fun _ => l) I) := by
  have := (r.reg.fd I).1
  obtain ⟨B, le, rk, o⟩ := r.reg.exists_dual (r.lines ok)
  have lt := Submodule.finrank_lt_finrank_of_lt ((r.reg.cobd_le (r.lines ok)).lt_of_not_ge a)
  rw [finrank_cobd' r.reg.inv, ← finrank_cobd' r.reg.inv_tate] at lt
  obtain ⟨b, hb, nb⟩ := SetLike.not_le_iff_exists.1 fun h => (lt.trans_le rk).not_ge (Submodule.finrank_mono h)
  obtain ⟨h, hh, nh⟩ := SetLike.not_le_iff_exists.1 a
  have := mt (r.cob (I := I) hh.1.1 (le hb).1 (mt Bundle.mem_range_iff.2 nb)) nh
  simp only [not_forall, mul_eq_zero, not_or] at this
  obtain ⟨q, n, x, y⟩ := this
  refine ⟨q, n, fun m => ?_⟩
  have (g) (hg : g ∈ SelmerCocycles₂ A ρ S L (fun _ => l) (insert (CrystallineAscent.shift q m) I)) : g ∈ SelmerCocycles₂ A ρ S L (fun _ => l) I ∧ val l q.φ g = 0 := by
    rw [mem_Sel_iff, Y_shift, Finset.forall_mem_insert] at hg
    have f : ∀ a ∈ I, val e a.φ b = 0 := co_self_eq_zero.1 (o b hb).2
    have s : val l q.τ g = 0 := by simpa +contextual [(o b hb).1 (locs v g) hg.1.2, f, y] using r.recip ok n hg.1 hg.2.2 (le hb)
    exact ⟨r.lower ok n hg.1 hg.2.2 s, by simpa [r.val_shift n.1 hg.1.1, s] using hg.2.1⟩
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (fun g hg => (this g hg).1) fun le => x (this h (le hh)).2)

theorem dual (a : Acyc A ρ S L l I) (m : o ∈ I) (φ : Module.Dual k _) (bd : Bd ρ v ≤ φ.ker) (y : k) (ne : L ≤ φ.ker → y ≠ 0) :
    ∃ b ∈ (ρ.tate A).cocycles A (lev K S I), b ∉ Cob (ρ.tate A) ∧ ∀ q, New q I 𝒞 → ∀ h ∈ Y A ρ S L (insert q I),
      (∀ a ∈ I, val l a.φ h = 0) ∧ val l q.τ h = 1 → val e q.φ b = φ (locs v h) + y * val l o.τ h := by
  obtain ⟨n, x, hx, -, rk⟩ := (IsGalUnit.of_field (Ln := ∅) (ℓ := fun _ => l) (e := 0) (D := Set.indicator {I | Acyc A ρ S L l I} 1) r.reg r.nonempty
    (by simp) (by simp)).gen
  obtain ⟨b, hb, eq⟩ := r.reg.dual_surj (r.lines ok) a hx rk (Sum.elim (fun t => -φ (x t)) fun a => if a.1 = o then -y else 0)
  have f (a) (m : a ∈ I) : val e a.φ b = if a = o then -y else 0 := by simpa [co_apply, m, val_apply] using congrFun eq (.inr ⟨a, m⟩)
  obtain ⟨B, hB⟩ := r.reg.exists_bilin (lev K S I) (S \ Z)
  obtain ⟨ψ, hψ⟩ := (B.flip ⟨b, hb⟩).exists_extend
  have e1 (y) (m : y ∈ L) : ψ y = pr A y b := (LinearMap.congr_fun hψ ⟨y, m⟩).trans (hB _ _)
  have le : L ≤ LinearMap.eqLocus ψ (-φ) := hx.ge.trans (sup_le
    (fun y m => ((e1 y (r.reg.bd m)).trans (r.reg.pairing_coboundary_eq_zero m hb.1)).trans (neg_eq_zero.2 (bd m)).symm)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun t =>
      (e1 _ (hx.le (Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩)))).trans (congrFun eq (.inl t)))))
  have e2 (y) (m : y ∈ L) : pr A y b = -φ y := (e1 y m).symm.trans (le m)
  refine ⟨b, hb.1, fun c => ?_, fun q n h hh g => ?_⟩
  · obtain ⟨t, rfl⟩ := Bundle.mem_range_iff.2 c
    refine ne (fun y m => neg_eq_zero.1 ((e2 y m).symm.trans (Finset.sum_eq_zero fun i _ =>
      (r.reg.rep.isTate _).pair_cobd' (r.reg.cocycle y m i) t))) ?_
    simpa [val_apply, dotProduct_mulVec, ((r.line o (ok.1 m)).tate A).row] using f o m
  have := r.recip ok n hh g.1 hb
  simp +contextual only [e2 (locs v h) hh.2, g.2, f, mul_ite, mul_zero, Finset.sum_ite_eq', m, if_true] at this
  linear_combination this

end Rich
end One

variable [Fintype ι] {ρ : ι → MatRep K.toSubgroup ν k} {L : ι → Submodule k (∀ i, Loc K.toSubgroup (v i) → ν → k)}
  (r : ∀ c, Rich A (ρ c) S Z (L c) 𝒞 z γ ζ l e)
include r

theorem exists_acyc (s : Finset ι) : ∃ I, IsDistinctLineSubset K I 𝒞 ∧ ∀ c ∈ s, Acyc A (ρ c) S (L c) l I := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨∅, by simp [IsDistinctLineSubset, Distinct]⟩
  | cons c s _ ih =>
    obtain ⟨I, ⟨ok, a⟩, min⟩ := (measure fun I => finrank k (SelmerCocycles₂ A (ρ c) S (L c) (fun _ => l) I)).wf.has_min {I | _} ih
    refine ⟨I, ok, (Finset.forall_mem_cons _ _).2 ⟨by_contra fun ne => ?_, a⟩⟩
    obtain ⟨q, n, lt⟩ := (r c).drop ok ne
    obtain ⟨m, hm⟩ := (s.eventually_all.2 fun c m => (r c).keep ok n (a c m)).exists
    exact min _ ⟨ok.insert ((r c).new_shift n m), hm⟩ (lt m)

theorem exists_generic (w : ι) {κ : Type} [Finite κ] (t : κ → ι) (α β : Marked p → κ → Module.Dual k (K.toSubgroup → ν → k)) :
    ∃ (o : _) (I : _) (h : ι → _), (IsDistinctLineSubset K I 𝒞 ∧ o ∈ I ∧ (∀ c, Acyc A (ρ c) S (L c) l I) ∧
      ∀ c, h c ∈ Y A (ρ c) S (L c) I ∧ ∀ a ∈ I, val l a.φ (h c) = if a = o then 1 else 0) ∧
    ∀ q, New q I 𝒞 → ∃ g : ι → _, (∀ c, g c ∈ Y A (ρ c) S (L c) (insert q I) ∧ (∀ a ∈ I, val l a.φ (g c) = 0) ∧ val l q.τ (g c) = 1) ∧
      ∀ i, α o i (h w) = β o i (h (t i)) → val l q.φ (h w) * α o i (g w) = val l q.φ (h (t i)) * β o i (g (t i)) := by
  obtain ⟨o, I, ok, mem, a⟩ : ∃ o I, IsDistinctLineSubset K I 𝒞 ∧ o ∈ I ∧ ∀ c, Acyc A (ρ c) S (L c) l I := by
    obtain ⟨I, ok, a⟩ := exists_acyc r .univ
    obtain ⟨q, n⟩ := (r w).exists_new I
    obtain ⟨m, hm⟩ := (eventually_all.2 fun c => (r c).keep ok n (a c (by simp))).exists
    exact ⟨_, _, ok.insert ((r w).new_shift n m), I.mem_insert_self _, hm⟩
  have (c : ι) : ∃ h ∈ Y A (ρ c) S (L c) I, ∀ a ∈ I, val l a.φ h = if a = o then 1 else 0 := by
    obtain ⟨h, y, x, hx, e, f⟩ := ((r c).reg.acyclic ((r c).lines ok) le_rfl (a c)).1 0 fun a => if a.1 = o then 1 else 0
    exact ⟨h, ⟨y, ((L c).add_mem_iff_left hx).1 ((show locs v h + x = 0 from funext e) ▸ zero_mem _)⟩, fun a m => by
      simpa [co_apply, m, val_apply] using congrFun f ⟨a, m⟩⟩
  choose h hh using this
  obtain ⟨⟨I, h⟩, st, min⟩ := (InvImage.wf (fun x : Finset (Marked p) × (ι → _) => {i | α o i (x.2 w) = β o i (x.2 (t i))}) wellFounded_lt).has_min
    {x | IsDistinctLineSubset K x.1 𝒞 ∧ o ∈ x.1 ∧ (∀ c, Acyc A (ρ c) S (L c) l x.1) ∧
      ∀ c, x.2 c ∈ Y A (ρ c) S (L c) x.1 ∧ ∀ a ∈ x.1, val l a.φ (x.2 c) = if a = o then 1 else 0} ⟨(I, h), ok, mem, a, hh⟩
  refine ⟨o, I, h, st, fun q n => ?_⟩
  obtain ⟨ok, mem, a, hh⟩ := st
  dsimp only at ok mem a hh
  choose g hg using fun c => (r c).green ok n (a c)
  obtain ⟨m, a', ne⟩ := ((eventually_all.2 fun c => ((r c).keep ok n (a c)).and (add_ne (val l q.φ (g c)))).and (eventually_all.2 fun i =>
    frac_ne (α o i (h w)) (val l q.φ (h w) * α o i (g w)) (val l q.φ (g w))
      (β o i (h (t i))) (val l q.φ (h (t i)) * β o i (g (t i))) (val l q.φ (g (t i))))).exists
  have n' := (r w).new_shift n m
  refine ⟨g, hg, fun i eq => by_contra fun no => min (_, fun c => h c - (val l q.φ (h c) / (m + val l q.φ (g c))) • g c)
    ⟨ok.insert n', I.subset_insert _ mem, fun c => (a' c).1, fun c => ?_⟩ ?_⟩
  · dsimp only
    rw [Y_shift, Finset.forall_mem_insert, if_neg (ne_of_mem_of_not_mem mem n'.not_mem).symm]
    exact ⟨sub_mem ⟨MatRep.cocycles_mono (lev_mono (I.subset_insert q)) (hh c).1.1, (hh c).1.2⟩ (Submodule.smul_mem _ _ (hg c).1),
      by simp [(r c).val_shift n.1 (hh c).1.1, (r c).val_shift n.1 (hg c).1.1, (hg c).2.2, (r c).val_τ ok n (hh c).1.1, (a' c).2],
      fun a m => by simp [(hh c).2 a m, (hg c).2.1 a m]⟩
  simp only [InvImage, map_sub, map_smul, smul_eq_mul, div_mul_eq_mul_div]
  exact ⟨fun j e => (ne j e).1, fun le => no (ne i (le eq)).2⟩

theorem exists_lines (w : ι) (N : Bool → Submodule k _) (bd : ∀ s, Bd (ρ w) v ≤ N s) (lt : ∀ s, ¬ L w ≤ N s)
    (sep : ∀ c ≠ w, ∀ h ∈ Coc (ρ w), ∀ h' ∈ Coc (ρ c), locs v h' ∈ L c → (∀ η ∈ core z, l ⬝ᵥ h η = l ⬝ᵥ h' η) → locs v h ∈ N false) :
    ∃ (I : _) (Γ : ι → k), IsDistinctLineSubset K I 𝒞 ∧ (∀ c, Acyc A (ρ c) S (L c) l I) ∧ (∀ c ≠ w, Γ c ≠ Γ w) ∧ ∃ o ∈ I,
      ∀ c, ∀ h ∈ Y A (ρ c) S (L c) I, (∀ a ∈ I, a ≠ o → val l a.φ h = 0) →
        val l o.τ h = val l o.φ h * Γ c ∧ (c = w → locs v h ∈ N true → val l o.φ h = 0) := by
  have (s : Bool) : ∃ φ : Module.Dual k _, N s ≤ φ.ker ∧ ¬ L w ≤ φ.ker := by
    obtain ⟨x, m, n⟩ := SetLike.not_le_iff_exists.1 (lt s)
    exact (Submodule.exists_le_ker_of_notMem n).imp fun φ h => ⟨h.2, fun le => h.1 (le m)⟩
  choose φ le ne using this
  obtain ⟨o, I, h, ⟨ok, mem, a, hh⟩, gen⟩ := exists_generic r w (κ := Bool ⊕ ι) (Sum.elim (fun _ => w) id)
    (fun o => Sum.elim (fun s => φ s ∘ₗ locs v) fun _ => val l o.τ) fun o => Sum.elim 0 fun _ => val l o.τ
  have off (s) : locs v (h w) ∉ N s := fun m => by
    obtain ⟨b, hb, nb, eq⟩ := (r w).dual ok (a w) mem (φ s) ((bd s).trans (le s)) 0 fun h => (ne s h).elim
    simpa [(hh w).2 o mem] using (mem_Sel_iff.1 ((r w).reg.cobd_le ((r w).lines ok) ((r w).cob (I := I) (hh w).1.1 hb nb fun q n => by
      obtain ⟨g, hg, e⟩ := gen q n
      simpa [eq q n _ (hg w).1 (hg w).2] using e (.inl s) (le s m)))).2 o mem
  refine ⟨I, fun c => val l o.τ (h c), ok, a, fun c n same => ?_, o, mem, fun c g y f => ?_⟩
  · choose b hb nb eq using fun c => (r c).dual ok (a c) mem 0 (by simp) 1 (by simp)
    obtain ⟨x, e⟩ := (r w).two (I := I) (r c) (hh w).1.1 (hb w) (hh c).1.1 (hb c) (nb w) fun q n => by
      obtain ⟨g, hg, e⟩ := gen q n
      simpa [fun c => eq c q n _ (hg c).1 (hg c).2] using e (.inr c) same.symm
    have y := Submodule.smul_mem _ x (hh c).1
    exact off false (sep c n _ (hh w).1.1.mul _ y.1.mul y.2 e)
  obtain ⟨t, e⟩ := a c (mem_Sel_iff.2 ⟨sub_mem y (Submodule.smul_mem _ (val l o.φ g) (hh c).1), fun x m => by
    rw [map_sub, map_smul, (hh c).2 x m]; split_ifs with e
    · simp [e]
    · simp [f x m e]⟩)
  refine ⟨by simpa [val_apply, ((r c).line o (ok.1 mem)).ρ_τ (r c).reg.rep, sub_eq_zero] using congrArg (val l o.τ) e.symm, ?_⟩
  rintro rfl m
  have : locs v (cobd (ρ c).lin t) ∈ N true := bd _ fun i _ => ⟨t, rfl⟩
  by_contra n
  rw [e, map_sub, Submodule.sub_mem_iff_right _ m, map_smul, Submodule.smul_mem_iff _ n] at this
  exact off _ this

end ArtinSoluble.L.Crys.CrystallineAscent
