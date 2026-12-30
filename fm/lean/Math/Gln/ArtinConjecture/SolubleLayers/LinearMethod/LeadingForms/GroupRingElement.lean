import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.AnticyclotomicTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.TwistByCharacter
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Lines Expansion Lead.Groups
open Lead (full)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {O O' ι : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] {L B : D.Layer} {Q Q' : Finset D.Probe} {S S' : LagrangianBundles.Lev D} {w : Place p} {Z : Set (Place p)}

theorem gal_split (L : D.Layer) : ∃ (k : ℕ) (σ : L.Gal), (∀ g, L.ωGal g = 1 → g ^ p ^ k = 1) ∧ σ ^ 2 = 1 ∧ L.ωGal σ = -1 := by
  obtain ⟨k, e⟩ := (R.Setting.Layer.isPGroup_ker (le_top : L ≤ ⊤)).exists_card_eq
  have key (a) (h : L.ωGal a = 1) : a ^ p ^ k = 1 := e ▸ congrArg Subtype.val (pow_card_eq_one' (G := (R.Setting.Layer.res (le_top : L ≤ ⊤)).ker) (x := ⟨a, by
    obtain ⟨g, rfl⟩ := L.toGal_surjective a
    rw [MonoidHom.mem_ker, R.Setting.Layer.res_toGal, R.Setting.Layer.toGal_eq_one]; exact D.mem_Kω.2 ⟨g.2, h⟩⟩))
  exact ⟨k, L.toGal D.σK ^ p ^ k, key, by rw [pow_right_comm, key _ (by simp)], by simpa using Odd.neg_one_pow (α := ℤˣ) D.p_odd.pow⟩

def IsPChar (η : L.Gal →* O) : Prop := ∃ k : ℕ, ∀ g, η g ^ p ^ k = 1

theorem exists_branch [IsDomain O] (η : L.Gal →* O) : ∃ (b : Bool) (ν : L.Gal →* O), IsPChar ν ∧ ∀ g, η g = ν g * (L.branchGal b g : ℤ) := by
  obtain ⟨k, σ, h, s, o⟩ := gal_split L
  have key (ν : L.Gal →* O) (e : ν σ = 1) : IsPChar ν := ⟨k, fun g => (Int.units_eq_one_or (L.ωGal g)).elim
    (fun a => by simpa using congrArg ν (h g a)) fun a => by simpa [e] using congrArg ν (h (g * σ) (by simp [a, o]))⟩
  rcases sq_eq_one_iff.1 (by rw [← map_pow, s, map_one] : η σ ^ 2 = 1) with e | e
  · exact ⟨false, η, key _ e, by simp [R.Setting.Layer.branchGal]⟩
  · exact ⟨true, η * (Int.castRingHom O).toMonoidHom.comp ((Units.coeHom ℤ).comp L.ωGal), key _ (by simp [e, o]),
      fun g => by rcases Int.units_eq_one_or (L.ωGal g) with a | a <;> simp [R.Setting.Layer.branchGal, a]⟩

theorem exists_univ (L : D.Layer) (u : IsUnit (2 : O)) : ∃ (A : Type) (_ : CommRing A) (i : O →+* A) (ν : L.Gal →* A), IsPChar ν ∧
    ∀ r : Bool → A, ∃ c : L.Gal → O, ∀ (K : Type) [CommRing K] (j : O →+* K) (η : L.Gal →* K), IsPChar η →
      ∃ e : A →+* K, e.comp i = j ∧ e ∘ ν = η ∧ ∀ b, ∑ g, j (c g) * (η g * (L.branchGal b g : ℤ)) = e (r b) := by
  obtain ⟨k, σ, h, s, o⟩ := gal_split L
  obtain ⟨v, hv⟩ := u.exists_left_inv
  obtain ⟨m, hm⟩ := D.p_odd.pow (n := k)
  have pw (g : L.Gal) : (g ^ 2) ^ p ^ k = 1 := h _ (by simp)
  let ν := (MonoidAlgebra.of O (Abelianization L.Gal)).comp Abelianization.of
  refine ⟨_, inferInstance, algebraMap O _, ν ^ (2 * (m + 1)), ⟨k, fun g => ?_⟩, fun r => ?_⟩
  · rw [MonoidHom.pow_apply, pow_mul, pow_right_comm, ← map_pow, ← map_pow, pw]; simp
  have : ∀ b, ∃ c : L.Gal → O, ∑ g, c g • ν g = r b := fun b => (Submodule.mem_span_range_iff_exists_fun O).1 <|
    MonoidAlgebra.induction_on (r b) (by rintro ⟨g⟩; exact Submodule.subset_span ⟨g, rfl⟩) (fun _ _ => add_mem) fun _ _ => Submodule.smul_mem _ _
  choose c hc using this
  refine ⟨fun g => v * (c false g + (L.ωGal g : ℤ) * c true g) + v * (c false (g * σ⁻¹) + (L.ωGal g : ℤ) * c true (g * σ⁻¹)), fun K _ j η ⟨n, hn⟩ => ?_⟩
  have one (g) (e : g ^ 2 = 1) : η g = 1 := by
    obtain ⟨a, ha⟩ := D.p_odd.pow (n := n)
    rw [← hn g, ← map_pow, ha, pow_succ, pow_mul, e]; simp
  obtain ⟨e, e1, e2⟩ : ∃ e : _ →+* K, (∀ g, e (ν g) = η g) ∧ ∀ a, e (algebraMap O _ a) = j a :=
    letI := j.toAlgebra
    ⟨(MonoidAlgebra.lift O _ _ (Abelianization.lift η.toHomUnits |> (Units.coeHom K).comp)).toRingHom, by simp [ν], AlgHom.commutes _⟩
  refine ⟨e, RingHom.ext e2, funext fun g => ?_, fun b => ?_⟩
  · rw [comp_apply, MonoidHom.pow_apply, map_pow, e1, show 2 * (m + 1) = p ^ k + 1 by omega, pow_succ, ← map_pow, one (g ^ _) (by rw [pow_right_comm, pw]), one_mul]
  have hj : j v * 2 = 1 := by simpa [map_ofNat] using congrArg j hv
  rw [Finset.sum_congr rfl fun g _ => by rw [map_add, add_mul], Finset.sum_add_distrib, add_comm, ← Equiv.sum_comp (Equiv.mulRight σ), ← Finset.sum_add_distrib, ← hc, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Algebra.smul_def, map_mul e, e1, e2, ← one_mul (j (c b g)), ← hj]
  rcases Int.units_eq_one_or (L.ωGal g) with a | a <;> cases b <;> simp [R.Setting.Layer.branchGal, a, o, one σ s] <;> ring

theorem IsPChar.isFin {η : L.Gal →* O} (h : IsPChar η) {T : KuriharaNumbers.KuriharaLevel D.K} (u : UnramOutside D.K L.U T.S) : T.IsFin (ofGal L η) := by
  obtain ⟨k, h⟩ := h
  have one (g) (a : g ∈ D.K) (b : g ∈ L.U) : ofGal L η g = 1 := by rw [ofGal, dif_pos a, (L.toGal_eq_one (g := ⟨g, a⟩)).2 b, map_one]
  exact KuriharaNumbers.KuriharaLevel.isFin_of (k := k) (fun g a h b => by simp only [ofGal, dif_pos a, dif_pos b, dif_pos (mul_mem a b), ← map_mul]; rfl)
    (fun g a => by rw [ofGal, dif_pos a, h]) L.U one fun w n g a b => one g b (u w n ⟨a, b⟩)

def Meas.baseFieldSystem (M : Meas X) (t b : Bool) : KuriharaNumbers.Sys D.B D.K X.Λ := M.sys t b .K

def Meas.blkAt (M : Meas X) (Q : Finset D.Probe) (t b : Bool) (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ O) (η : L.Gal → O) : Finset Q → O :=
  (M.baseFieldSystem t b).lead (x.mul (ofGal L η)) fun q : Q => q.1.toMarked

variable (L) in
def IsRamifiedLevel (T : KuriharaNumbers.KuriharaLevel D.K) : Prop := D.pR ⊆ T.S ∧ UnramOutside D.K L.U T.S ∧ AllGood D T.S

namespace Meas.Layers
variable (hM : M.Layers) (hQ : L.Splits Q) {x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ O} (r : IsRamifiedLevel L x.T) (one : ∀ q : D.Probe, x.ch q.φ = 1) (t : Bool) {η : L.Gal →* O}
include hM

theorem heckePolynomial_eq_of_testPlace (b) (q : D.Probe) : (M.baseFieldSystem t b).H q.w = X.H q.w := (M.sys_frob t b .K q.notMem_pPlaces (φ := q.φK) q.isDeep.isFrob).trans <| by
  rw [D.eulerPoly_deep_Kω (φ := q.φK) ((q.isDeep.isFrob.isDeep_iff q.notMem_pPlaces).1 q.isDeep.deep) (D.K1_le_Kω q.φ_mem_K1), hM.H_K]

include hQ r one

theorem baseFieldSystem_through_mul_ofGal (b) (h : IsPChar η) : (M.baseFieldSystem t b).Thru (x.mul (ofGal L η)) fun q : Q => q.1.toMarked where
  odd := D.p_ne_two
  complex := D.K_complex
  norm := KuriharaNumbers.Sys.NormRel.mono (θ := M.baseFieldSystem t b) (hM.normRel t b .K fun _ => rfl) r.1
  const w n := (M.sys_const t b .K).trans (by rw [hM.H_K, hM.H_coeff_zero w (n <| r.1 ·)])
  new := ⟨fun q => q.1.isDeep, fun _ => r.2.2.probe _, fun i j g hg e => Subtype.ext (hQ.distinct _ i.2 _ j.2 ⟨g, hg, e⟩)⟩
  root q := by rw [hM.heckePolynomial_eq_of_testPlace, hM.eval_one_H_probe_eq_zero₂]
  one q := by
    have f := q.1.isDeep.isFrob
    refine ((KuriharaNumbers.BoundaryTwist.isMul (x := x) (h.isFin r.2.1)).ch _ f.1).trans ?_
    rw [one, ofGal, dif_pos (by exact f.1), (L.toGal_eq_one (g := ⟨_, f.1⟩)).2 (hQ.split _ q.2 ⟨f.mem_D, f.1⟩)]; simp

theorem exists_blk (J) : ∃ c : L.Gal → O, ∀ (K : Type) [CommRing K] (j : O →+* K) (η : L.Gal →* K), IsPChar η →
    ∀ b, ∑ g, j (c g) * (η g * (L.branchGal b g : ℤ)) = M.blkAt Q t b (x.map j) η J := by
  have : IsUnit ((2 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 D.p_odd.coprime_two_right)
  obtain ⟨A, _, i, ν, hν, h⟩ := exists_univ L (O := O) (by simpa only [Nat.cast_ofNat, map_ofNat] using this.map (x.coef.comp (algebraMap ℤ_[p] _)))
  refine (h fun b => M.blkAt Q t b (x.map i) ν J).imp fun c h K _ j η hη b => ?_
  obtain ⟨e, rfl, e2, e3⟩ := h K j η hη
  rw [e3, blkAt, ← (hM.baseFieldSystem_through_mul_ofGal hQ (x := x.map i) r (fun q => (congrArg i (one q)).trans i.map_one) t b hν).lead_map,
    KuriharaNumbers.BoundaryTwist.mul_map (x := x.map i) (hν.isFin r.2.1), show e ∘ ofGal L ν = ofGal L η from funext fun g => by simp [← e2, ofGal, apply_dite e]]
  rfl

theorem blkAt_raise [IsDomain O] (b) (h : IsPChar η) {T} (l : x.T ≤ T) (g : AllGood D T.S)
    (tr : ∀ w, D.Good w → ∀ φ, w.IsFrob D.K φ → ∀ P : Polynomial X.Λ, P.eval₂ x.coef (x.ch φ) = 0 → P = 0) :
    ∃ c ≠ 0, ∀ J, M.blkAt Q t b (x.raise l) η J = c * M.blkAt Q t b x η J := by
  have th := hM.baseFieldSystem_through_mul_ofGal hQ r one t b h
  have f := h.isFin r.2.1
  rw [blkAt, ← KuriharaNumbers.BoundaryTwist.mul_raise f]
  refine ⟨_, nonZeroDivisors.ne_zero ?_, th.lead_raise l fun _ => g.probe _⟩
  refine (M.baseFieldSystem t b).base.eul_mem ((nonZeroDivisors O).comap (x.mul (ofGal L η)).iwasawaTwist) fun w m φ hφ => mem_nonZeroDivisors_of_ne_zero fun z => ?_
  have e : (x.mul (ofGal L η)).ch φ = _ := (KuriharaNumbers.BoundaryTwist.isMul f).ch _ hφ.1
  rw [System.apply_euler, ← KuriharaNumbers.BoundaryTwist.coef, ← KuriharaNumbers.BoundaryTwist.ch, KuriharaNumbers.BoundaryTwist.coef_mul f, e, Polynomial.eval_map, ofGal, dif_pos (by exact hφ.1)] at z
  let _ := x.coef.toAlgebra
  obtain ⟨k, h⟩ := h
  have e := IsAlgebraic.pow (R := X.Λ) (a := x.ch φ * η (L.toGal ⟨φ, hφ.1⟩)) ⟨(M.baseFieldSystem t b).H w, fun e => by simpa [e] using th.const w m.2, z⟩ (p ^ k)
  rw [mul_pow, h, mul_one] at e
  obtain ⟨P, n, e⟩ := e.of_pow (pow_pos D.p_odd.pos k)
  exact n (tr w (g w m.1 (m.2 <| x.T.level.pPlaces_subset ·)) φ hφ P e)

end Meas.Layers
end ArtinSoluble.L.SliceTheory
