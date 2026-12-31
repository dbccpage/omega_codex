import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Representability
import Gln.ArtinConjecture.AllFields.Lifts.TameInertia.Inertia
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.Tor
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S₀ S T : F.Lev} {A R R' k k' : Type} [CommRing A] [CommRing R] [CommRing R'] [Field k] [Field k']
variable (f : 𝒴 n b S →+* R) {v : F.Prime} {g h : F.G}

def rep : F.G →* Ot (pt f).t := letI := f.toAlgebra; ⟨⟨fun g => Ot.of _ ((pt f).x g).y, congrArg El.y (isLift_pt f).one⟩, (isLift_pt f).mul_y⟩
def mat : F.G →* Mat n R := (Ot.mat _).toMonoidHom.comp (rep f)
theorem mat_apply (g) : mat f g = (pt f).mat g := rfl
theorem mat_comp (j : R →+* R') (g) : (pt (j.comp f)).mat g = ((pt f).mat g).map j := (map_toMat (pt f).t j _).symm

theorem linear_eq [Algebra (𝒴 n b S) R] (L : Mat n (𝒴 n b S) →ₗ[𝒴 n b S] R) {r : R}
    (H : ∀ N, IsGalPExt p F.G N → ∃ u : F.G, ↑u ∈ N ∧ L ((universalLift n b S).x u).y = r) : r = L 1 := by
  refine sub_eq_zero.1 (IsCont.krull (Submodule.fg_range L) fun m => ?_)
  have N := Nil.nil_of_loc (isLocLift_universalLift n b S) (Ideal.Quotient.mk (maximalIdeal _ ^ m)) Ideal.mk_ker.ge
  obtain ⟨u, a, rfl⟩ := H _ N.galPExt
  have e := ((Subgroup.mem_map_iff_mem F.G.subtype_injective).1 a).2.trans (El.map_one (Ideal.Quotient.mk _)).symm
  rw [← map_sub, Matrix.matrix_eq_sum_single (_ - 1), ringJacobson_eq_maximalIdeal]
  simp only [map_sum]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [← mul_one ((((universalLift n b S).x u).y - 1) i j), ← smul_eq_mul, ← Matrix.smul_single, map_smul]
  exact Submodule.smul_mem_smul (Ideal.Quotient.eq.1 (congrFun₂ (congrArg El.y e) i j)) ⟨_, rfl⟩

theorem exists_linear (L : Mat n R →ₗ[R] R) : letI := f.toAlgebra; ∃ L' : Mat n (𝒴 n b S) →ₗ[𝒴 n b S] R, ∀ g, L' ((universalLift n b S).x g).y = L ((pt f).x g).y :=
  letI := f.toAlgebra; ⟨L.restrictScalars _ ∘ₗ (Algebra.linearMap _ R).mapMatrix, fun _ => rfl⟩

theorem form_eq (L : Mat n R →ₗ[R] R) {r : R} (H : ∀ N, IsGalPExt p F.G N → ∃ u : F.G, ↑u ∈ N ∧ L ((pt f).x u).y = r) : r = L ((pt f).x 1).y := by
  let _ := f.toAlgebra
  obtain ⟨L', e⟩ := exists_linear f L
  rw [← e, (isLocLift_universalLift n b S).one]
  exact linear_eq L' (by simpa only [e] using H)

theorem kill {K : Subgroup (𝔾 p)} (le : K ≤ F.G) {Z} (ψ : K →* R) (L : Mat n R →ₗ[R] R) (e : ∀ g, L ((pt f).x (Subgroup.inclusion le g)).y = ψ g)
    (unr : ∀ w ∉ Z, ∀ g : K, ↑g ∈ Place.I w → ψ g = 1) {g} (m : g ∈ clKer K Z) : ψ g = 1 := by
  refine (form_eq f L fun N ⟨o, _, _, a, pw⟩ => ?_).trans ((e 1).trans ψ.map_one)
  have : clKer K Z ≤ ψ.ker ⊔ N.subgroupOf K := sInf_le ⟨Subgroup.isOpen_mono le_sup_right (o.preimage continuous_subtype_val),
    le_sup_of_le_left ((Abelianization.commutator_subset_ker ψ.toHomUnits).trans ψ.ker_toHomUnits.le),
    ⟨a, fun g => Subgroup.mem_sup_right (pw g (le g.2))⟩, fun w z g i => Subgroup.mem_sup_left (unr w z g i)⟩
  obtain ⟨x, k, u, mu, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (this m)
  exact ⟨Subgroup.inclusion le u, mu, by rw [e, map_mul, ψ.mem_ker.1 k, one_mul]⟩

variable {w : Place p} (t : w ∉ pPlaces p)
include t

theorem tame_pow (i : ↑g ∈ w.I) (m : ℕ) : w.tame (g.1 ^ m) = w.tame g * m := by
  induction m with
  | zero => simpa using w.tame_mul 1 1
  | succ m ih => simp [pow_succ', w.tame_mul, Cheb.eps_I t i, ih]; ring

theorem rep_of_dvd (i : ↑g ∈ w.I) (j : ↑h ∈ w.I) (d : w.tame g ∣ w.tame h) (e : rep f g = 1) : rep f h = 1 := by
  let _ := f.toAlgebra
  have cl : IsClosed {g | rep f g = 1} := by
    convert isClosed_iInter fun i => isClosed_iInter fun k => ((isLift_pt f).cont_y i k).isClosed_eq (.const ((1 : Mat n R) i k)) using 1
    ext g; simp only [Set.mem_iInter]; exact Matrix.ext_iff.symm
  have cl := ((cl.inter (w.isClosed_I.preimage continuous_subtype_val)).isCompact.image (w.continuous_tame.comp continuous_subtype_val)).isClosed
  obtain ⟨c, d⟩ := d
  obtain ⟨z, ⟨k, l⟩, e⟩ : ∃ z : F.G, (rep f z = 1 ∧ ↑z ∈ w.I) ∧ w.tame z = w.tame g * c :=
    PadicInt.denseRange_natCast.induction_on c (cl.preimage (continuous_const_mul _)) fun m => ⟨g ^ m, ⟨by simp [e], pow_mem i m⟩, tame_pow t i m⟩
  obtain ⟨u, rfl⟩ := mul_left_surjective z h
  rw [map_mul, k, one_mul, ← (rep f).map_one]
  refine Matrix.ext fun a c => form_eq f (Matrix.entryLinearMap R R a c) fun N ⟨o, _, _, a, pw⟩ => ⟨u, ?_, rfl⟩
  obtain ⟨m, nd, k⟩ := TamePlaces.TameInertia₂.pow_mem_of_tame t ((w.I.mul_mem_cancel_left l).1 j) (by simpa [w.tame_mul, e] using d) (o.mem_nhds N.one_mem)
  obtain ⟨x, y, e⟩ := ((Fact.out : p.Prime).coprime_pow_of_not_dvd (m := a) nd).isCoprime
  have := N.mul_mem (N.zpow_mem k x) (N.zpow_mem (pw u u.2) y)
  rwa [← zpow_natCast, ← zpow_natCast, ← zpow_mul', ← zpow_mul', ← zpow_add, e, zpow_one] at this

theorem commute_pow (d : ↑g ∈ w.D) (i : ↑h ∈ w.I) {a : ℕ} (e : rep f h ^ p ^ a = 1) : Commute (rep f g ^ p ^ a) (rep f h) := by
  obtain ⟨c, k⟩ := dvd_sub_pow_of_dvd_sub (F.mu g g.2) a
  obtain ⟨u, hu : h * u = _⟩ := mul_left_surjective h (g ^ p ^ a * h * (g ^ p ^ a)⁻¹)
  have hv : h.1 * u = g.1 ^ p ^ a * h * (g.1 ^ p ^ a)⁻¹ := congrArg Subtype.val hu
  have x := w.tame_conj (g.1 ^ p ^ a) (Cheb.eps_I t i)
  rw [← hv, w.tame_mul, Cheb.eps_I t i, map_pow] at x
  have := rep_of_dvd f t (g := h ^ p ^ a) (h := u) (pow_mem i _) ((w.I.mul_mem_cancel_left i).1 (hv ▸ Place.conj_mem_I (pow_mem d _) i))
    ⟨p * c, by rw [Subgroup.coe_pow, tame_pow t i]; push_cast at x ⊢; linear_combination x + w.tame h * k⟩ (by simpa using e)
  simpa [this, commute_iff_eq] using (congrArg (rep f) (eq_mul_inv_iff_mul_eq.1 hu)).symm

end ArtinAllFields.GaloisLifts.LiftingRing.Tor
