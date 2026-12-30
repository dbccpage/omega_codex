import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnramifiedEulerFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.EulerPolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
namespace x2
open AutomorphicTensorProduct

theorem nth_eq (α : ℂ) (hα : α ≠ 0) {m : ℕ} (m0 : 0 < m) : ∃ t : Multiset ℂ, t = nthRoots m α ∧
    ∀ d : ℤ, (t.map (· ^ (-d))).sum = m * (if (m : ℤ) ∣ d then α ^ (-(d / m)) else 0) := by
  obtain ⟨t, t0, te, ts⟩ := LocalLanglandsCorrespondence.ml.exists_eulP_eq_expand α hα m m0
  refine ⟨t, ?_, ts⟩
  have e := BaseChangeAndInduction.eulerPoly_bind_nthRoots m0 ({α} : Multiset ℂ)
  rw [Multiset.singleton_bind] at e
  refine BaseChangeAndInduction.eq_of_eulerPoly_eq (fun a ha e0 => t0 (e0 ▸ ha)) (fun a ha e0 => ?_) (te.trans e.symm)
  rw [e0] at ha
  have := (mem_nthRoots m0).1 ha
  rw [zero_pow m0.ne'] at this
  exact hα this.symm

theorem nth_pow (α : ℂ) (hα : α ≠ 0) {m f : ℕ} (m0 : 0 < m) (f0 : 0 < f) :
    (nthRoots m α).map (· ^ f) = Nat.gcd m f • nthRoots (m / Nat.gcd m f) (α ^ (f / Nat.gcd m f)) := by
  have g0 : 0 < Nat.gcd m f := Nat.gcd_pos_of_pos_left _ m0
  obtain ⟨a, ha⟩ : Nat.gcd m f ∣ m := Nat.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : Nat.gcd m f ∣ f := Nat.gcd_dvd_right _ _
  set g := Nat.gcd m f with hg
  have cop : Nat.Coprime a b := by
    have := Nat.coprime_div_gcd_div_gcd (m := m) (n := f) g0
    rwa [← hg, Nat.div_eq_of_eq_mul_right g0 ha, Nat.div_eq_of_eq_mul_right g0 hb] at this
  rw [Nat.div_eq_of_eq_mul_right g0 ha, Nat.div_eq_of_eq_mul_right g0 hb]
  have a0 : 0 < a := Nat.pos_of_ne_zero fun e => by simp [e] at ha; omega
  obtain ⟨t, rfl, ts⟩ := nth_eq α hα m0
  obtain ⟨t', rfl, ts'⟩ := nth_eq (α ^ b) (pow_ne_zero _ hα) a0
  refine AutomorphicRepresentationsGL.psum_inj fun k => ?_
  have e1 := ts (-((f * k : ℕ) : ℤ))
  have e2 := ts' (-(k : ℤ))
  simp only [neg_neg, zpow_natCast] at e1 e2
  rw [Multiset.map_map]
  have l1 : ((fun x : ℂ => x ^ k) ∘ fun x : ℂ => x ^ f) = fun x => x ^ (f * k) := by
    funext x; simp [pow_mul]
  rw [l1, e1, Multiset.map_nsmul, Multiset.sum_nsmul, e2]
  have dv : (m : ℤ) ∣ -((f * k : ℕ) : ℤ) ↔ (a : ℤ) ∣ -(k : ℤ) := by
    rw [Int.dvd_neg, Int.dvd_neg, Int.natCast_dvd_natCast, Int.natCast_dvd_natCast, ha, hb, mul_assoc,
      Nat.mul_dvd_mul_iff_left g0]
    exact cop.dvd_mul_left
  by_cases hd : (a : ℤ) ∣ -(k : ℤ)
  · rw [if_pos (dv.2 hd), if_pos hd]
    obtain ⟨c, hc⟩ : a ∣ k := by simpa [Int.dvd_neg, Int.natCast_dvd_natCast] using hd
    subst hc
    have a0' : (a : ℤ) ≠ 0 := by exact_mod_cast a0.ne'
    have g0' : (g : ℤ) ≠ 0 := by exact_mod_cast g0.ne'
    have q1 : -(-((f * (a * c) : ℕ) : ℤ) / (m : ℤ)) = ((b * c : ℕ) : ℤ) := by
      have : -((f * (a * c) : ℕ) : ℤ) = (m : ℤ) * (-((b * c : ℕ) : ℤ)) := by
        rw [ha, hb]; push_cast; ring
      rw [this, Int.mul_ediv_cancel_left _ (by exact_mod_cast m0.ne')]; ring
    have q2 : -(-((a * c : ℕ) : ℤ) / (a : ℤ)) = (c : ℤ) := by
      have : -((a * c : ℕ) : ℤ) = (a : ℤ) * (-(c : ℤ)) := by push_cast; ring
      rw [this, Int.mul_ediv_cancel_left _ a0']; ring
    rw [q1, q2, zpow_natCast, zpow_natCast, pow_mul, nsmul_eq_mul, ha]
    push_cast; ring
  · rw [if_neg (fun h => hd (dv.1 h)), if_neg hd]; simp

theorem nth_ne {m : ℕ} (m0 : 0 < m) {b a : ℂ} (hb : b ≠ 0) (ha : a ∈ nthRoots m b) : a ≠ 0 := fun e => by
  have := (mem_nthRoots m0).1 ha
  rw [e, zero_pow m0.ne'] at this
  exact hb this.symm

theorem bind_pow (s : Multiset ℂ) (hs : ∀ a ∈ s, a ≠ 0) {m f : ℕ} (m0 : 0 < m) (f0 : 0 < f) :
    (s.bind (nthRoots m)).map (· ^ f) =
      Nat.gcd m f • (s.map (· ^ (f / Nat.gcd m f))).bind (nthRoots (m / Nat.gcd m f)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.cons_bind, Multiset.map_add, this, nth_pow a (hs a (Multiset.mem_cons_self a s)) m0 f0,
      Multiset.map_cons, Multiset.cons_bind, nsmul_add]

theorem eul_nsmul (g : ℕ) (t : Multiset ℂ) : eulerPolynomial₂ (g • t) = eulerPolynomial₂ t ^ g := by
  simp [eulerPolynomial₂, Multiset.map_nsmul, Multiset.prod_nsmul]

theorem eul_pow (s : Multiset ℂ) (hs : ∀ a ∈ s, a ≠ 0) {m f : ℕ} (m0 : 0 < m) (f0 : 0 < f) :
    eulerPolynomial₂ ((s.bind (nthRoots m)).map (· ^ f)) =
      expand ℂ (m / Nat.gcd m f) (eulerPolynomial₂ (s.map (· ^ (f / Nat.gcd m f)))) ^ Nat.gcd m f := by
  have a0 : 0 < m / Nat.gcd m f := Nat.div_pos (Nat.gcd_le_left _ m0) (Nat.gcd_pos_of_pos_left _ m0)
  rw [bind_pow s hs m0 f0, eul_nsmul, BaseChangeAndInduction.eulerPoly_bind_nthRoots a0]

theorem eulP_map_pow_eq_prod_expand_mackey {ι : Type} (V : Finset ι) (s : ι → Multiset ℂ) (m : ι → ℕ) (m0 : ∀ w ∈ V, 0 < m w)
    (hs : ∀ w ∈ V, ∀ a ∈ s w, a ≠ 0) (t : Multiset ℂ) (ht : ∀ a ∈ t, a ≠ 0) {f : ℕ} (f0 : 0 < f)
    (e : eulerPolynomial₂ t = ∏ w ∈ V, expand ℂ (m w) (eulerPolynomial₂ (s w))) :
    eulerPolynomial₂ (t.map (· ^ f)) = ∏ w ∈ V, expand ℂ (m w / Nat.gcd (m w) f)
      (eulerPolynomial₂ ((s w).map (· ^ (f / Nat.gcd (m w) f)))) ^ Nat.gcd (m w) f := by
  have ht' : t = ∑ w ∈ V, (s w).bind (nthRoots (m w)) := by
    refine BaseChangeAndInduction.eq_of_eulerPoly_eq ht (fun a ha => ?_) ?_
    · obtain ⟨w, hw, h⟩ := Multiset.mem_sum.1 ha
      obtain ⟨b, hb, h'⟩ := Multiset.mem_bind.1 h
      exact nth_ne (m0 w hw) (hs w hw b hb) h'
    · rw [e, LocalLanglandsCorrespondence.ml.eulerPoly_finset_sum]
      exact Finset.prod_congr rfl fun w hw => (BaseChangeAndInduction.eulerPoly_bind_nthRoots (m0 w hw) _).symm
  have ms : t.map (· ^ f) = ∑ w ∈ V, ((s w).bind (nthRoots (m w))).map (· ^ f) := by
    rw [ht']; exact map_sum (Multiset.mapAddMonoidHom (· ^ f)) _ V
  rw [ms, LocalLanglandsCorrespondence.ml.eulerPoly_finset_sum]
  exact Finset.prod_congr rfl fun w hw => eul_pow _ (hs w hw) (m0 w hw) f0
end x2
end TotallyRealFunctoriality
end
end
section
open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
namespace x2
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
variable {F K L M : Fld} [NumberField F] [NumberField K] [NumberField L] [NumberField M]

abbrev pp (k : Fld) [NumberField k] (v : AutomorphicTensorProduct.Pl k) (P : Ideal Zb) (hP : P.IsMaximal) (o : P.under (𝓞 k) = v.asIdeal) : Pt :=
  ⟨k, inferInstance, v, P, hP, o⟩

theorem deg_zpow (x : Pt) {g : G} (hg : g ∈ x.W) (n : ℤ) : deg x.k x.P (g ^ n) = n * deg x.k x.P g := by
  have e := map_zpow (LocalLanglandsCorrespondence.ml.weilDegreeHom₆ x) ⟨g, hg⟩ n
  have e2 := congrArg Multiplicative.toAdd e
  rw [toAdd_zpow] at e2
  simpa [LocalLanglandsCorrespondence.ml.weilDegreeHom₆, smul_eq_mul] using e2
theorem deg_inv (x : Pt) {g : G} (hg : g ∈ x.W) : deg x.k x.P g⁻¹ = -deg x.k x.P g := by
  have := deg_zpow x hg (-1)
  simpa using this

section sub
variable {h : F ≤ K} {v : AutomorphicTensorProduct.Pl F} {w : AutomorphicTensorProduct.Pl K} {P : Ideal Zb} (hP : P.IsMaximal) (ov : P.under (𝓞 F) = v.asIdeal)
  (ow : P.under (𝓞 K) = w.asIdeal)
include ov ow
theorem under_eq_place : und h w = v := by
  have := under_eq_placeUnder_of_under (h := h) ow
  exact IsDedekindDomain.HeightOneSpectrum.ext (this.symm.trans ov)
include hP in
theorem sub_data (h : F ≤ K) (hI : LocalInertiaGroup F P ≤ Gal K) : 0 < fd h w ∧
    WW K P = WW F P ⊓ Gal K ∧ (∀ g ∈ WW K P, deg F P g = fd h w * deg K P g) ∧
    ∀ g ∈ WW F P, (g ∈ Gal K ↔ (fd h w : ℤ) ∣ deg F P g) := by
  have l : (pp F v P hP ov).IsLocalExtension (pp K w P hP ow) := ⟨h, rfl⟩
  obtain ⟨hyW, f, f0, hq, hdeg, -, -⟩ := WeilDeligneTheory.weil.sub _ _ l
  have hfd : fd h w = f := by
    have p1 := WeilDeligneTheory.weil.phi (pp F v P hP ov)
    have p2 := WeilDeligneTheory.weil.phi (pp K w P hP ow)
    have := Nat.log_pow p1.2.2.1 f
    rw [← hq, p1.2.2.2, p2.2.2.2] at this
    rw [fd, under_eq_place (h := h) ov ow]
    exact this
  rw [hfd]
  refine ⟨f0, hyW, hdeg, fun g hg => ⟨fun m => ?_, ?_⟩⟩
  · exact ⟨_, hdeg g (hyW ▸ Subgroup.mem_inf.2 ⟨hg, m⟩)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨hΦ, hΦd, -⟩ := WeilDeligneTheory.weil.phi (pp K w P hP ow)
    have hΦx : Phi K P ∈ WW F P := by
      have := hΦ; rw [show (pp K w P hP ow).W = _ from hyW] at this; exact (Subgroup.mem_inf.1 this).1
    have hdΦ : deg F P (Phi K P) = -f := by
      have := hdeg _ hΦ
      rw [show deg (pp K w P hP ow).k (pp K w P hP ow).P (Phi (pp K w P hP ow).k (pp K w P hP ow).P) = -1 from hΦd] at this
      simpa using this
    have hz : Phi K P ^ n ∈ WW F P := zpow_mem hΦx _
    have h0 : deg F P (g * Phi K P ^ n) = 0 := by
      rw [show deg F P (g * Phi K P ^ n) = deg F P g + deg F P (Phi K P ^ n) from WeilDeligneTheory.weil.mul (pp F v P hP ov) g hg _ hz,
        show deg F P (Phi K P ^ n) = n * deg F P (Phi K P) from deg_zpow (pp F v P hP ov) hΦx n, hdΦ, hn]
      ring
    have hII := (WeilDeligneTheory.weil.ker (pp F v P hP ov) _ (mul_mem hg hz)).1.1 h0
    have e : g = (g * Phi K P ^ n) * (Phi K P ^ n)⁻¹ := by simp
    rw [e]
    have hΦk : Phi K P ∈ Gal K := by
      have := hΦ; rw [show (pp K w P hP ow).W = _ from hyW] at this; exact (Subgroup.mem_inf.1 this).2
    exact mul_mem (hI hII) (inv_mem (zpow_mem hΦk _))
end sub

section comp
variable (h : F ≤ K) (hL : F ≤ L) (hK : K ≤ M) (hM : L ≤ M)
variable {v : AutomorphicTensorProduct.Pl F} {w : AutomorphicTensorProduct.Pl K} {x : AutomorphicTensorProduct.Pl L} {y : AutomorphicTensorProduct.Pl M} {P : Ideal Zb} (hP : P.IsMaximal)
  (ov : P.under (𝓞 F) = v.asIdeal) (ow : P.under (𝓞 K) = w.asIdeal) (ox : P.under (𝓞 L) = x.asIdeal)
  (oy : P.under (𝓞 M) = y.asIdeal)

theorem deg_surj (x₀ : Pt) (n : ℤ) : Phi x₀.k x₀.P ^ (-n) ∈ x₀.W ∧ deg x₀.k x₀.P (Phi x₀.k x₀.P ^ (-n)) = n := by
  obtain ⟨hΦ, hd, -⟩ := WeilDeligneTheory.weil.phi x₀
  exact ⟨zpow_mem hΦ _, by rw [deg_zpow x₀ hΦ, hd]; ring⟩

include hP ov ow ox oy in
theorem fd_lcm (dM : Gal M = Gal K ⊓ Gal L) (hI : LocalInertiaGroup F P ≤ Gal M) :
    fd hM y = fd h w / Nat.gcd (fd h w) (fd hL x) ∧ fd hK y = fd hL x / Nat.gcd (fd h w) (fd hL x) := by
  have IK : LocalInertiaGroup F P ≤ Gal K := hI.trans (Gal_anti hK)
  have IL : LocalInertiaGroup F P ≤ Gal L := hI.trans (Gal_anti hM)
  obtain ⟨m0, -, -, mK⟩ := sub_data hP ov ow h IK
  obtain ⟨f0, -, -, mL⟩ := sub_data hP ov ox hL IL
  obtain ⟨-, -, -, mM⟩ := sub_data hP ov oy (h.trans hK) hI
  have e1 : fd (h.trans hK) y = fd h w * fd hK y := by rw [BaseChangeAndInduction.fd_trans h hK y, under_eq_place (h := hK) ow oy]
  have e2 : fd (h.trans hK) y = fd hL x * fd hM y := by
    have : fd (hL.trans hM) y = fd hL x * fd hM y := by rw [BaseChangeAndInduction.fd_trans hL hM y, under_eq_place (h := hM) ox oy]
    exact this
  have key : ∀ n : ℤ, ((fd (h.trans hK) y : ℕ) : ℤ) ∣ n ↔ ((fd h w : ℕ) : ℤ) ∣ n ∧ ((fd hL x : ℕ) : ℤ) ∣ n := fun n => by
    obtain ⟨a, b⟩ := deg_surj (pp F v P hP ov) n
    have a' : Phi F P ^ (-n) ∈ WW F P := a
    have b' : deg F P (Phi F P ^ (-n)) = n := b
    have c1 := mM _ a'
    have c2 := mK _ a'
    have c3 := mL _ a'
    rw [b'] at c1 c2 c3
    rw [← c1, ← c2, ← c3, dM]; rfl
  set m := fd h w
  set f := fd hL x
  set f₂ := fd (h.trans hK) y
  have d1 : f₂ ∣ Nat.lcm m f := Int.natCast_dvd_natCast.1 ((key _).2
    ⟨Int.natCast_dvd_natCast.2 (Nat.dvd_lcm_left _ _), Int.natCast_dvd_natCast.2 (Nat.dvd_lcm_right _ _)⟩)
  have d2 := (key f₂).1 dvd_rfl
  have d3 : Nat.lcm m f ∣ f₂ := Nat.lcm_dvd (Int.natCast_dvd_natCast.1 d2.1) (Int.natCast_dvd_natCast.1 d2.2)
  have e3 : f₂ = Nat.lcm m f := Nat.dvd_antisymm d1 d3
  have g0 : 0 < Nat.gcd m f := Nat.gcd_pos_of_pos_left _ m0
  have gl := Nat.gcd_mul_lcm m f
  rw [← e3] at gl
  constructor
  · refine (Nat.div_eq_of_eq_mul_right g0 ?_).symm
    refine Nat.eq_of_mul_eq_mul_left f0 ?_
    rw [mul_comm f m, ← gl, e2]; ring
  · refine (Nat.div_eq_of_eq_mul_right g0 ?_).symm
    refine Nat.eq_of_mul_eq_mul_left m0 ?_
    rw [← gl, e1]; ring
end comp
end x2
end TotallyRealFunctoriality
end
end
section
open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
namespace x2
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
variable {F K L M : Fld} [NumberField F] [NumberField K] [NumberField L] [NumberField M]
variable (h : F ≤ K) (hL : F ≤ L) (hK : K ≤ M) (hM : L ≤ M)
variable {v : AutomorphicTensorProduct.Pl F} {w : AutomorphicTensorProduct.Pl K} {x : AutomorphicTensorProduct.Pl L} {P : Ideal Zb} (hP : P.IsMaximal)
  (ov : P.under (𝓞 F) = v.asIdeal) (ow : P.under (𝓞 K) = w.asIdeal) (ox : P.under (𝓞 L) = x.asIdeal)

def plM (M : Fld) [NumberField M] (Q : Ideal Zb) (hQ : Q.IsMaximal) : AutomorphicTensorProduct.Pl M := (ptP M inferInstance Q hQ).v
theorem placeOfMaximal_asIdeal (Q : Ideal Zb) (hQ : Q.IsMaximal) : (plM M Q hQ).asIdeal = Q.under (𝓞 M) := rfl

theorem dec_inf {d : G} (hd : d • P = P) (hF : d ∈ Gal F) : d ∈ (pp F v P hP ov).D := ⟨mem_Dec.2 hd, hF⟩

include hP ov ow ox in
theorem card_le (dM : Gal M = Gal K ⊓ Gal L) (dis : ∀ s ∈ Gal F, ∃ r ∈ Gal K, ∃ l ∈ Gal L, r = l * s)
    (hI : LocalInertiaGroup F P ≤ Gal M) (S : Finset (AutomorphicTensorProduct.Pl M)) (hS : ∀ y ∈ S, und hM y = x ∧ und hK y = w) :
    S.card ≤ Nat.gcd (fd h w) (fd hL x) := by
  have IK : LocalInertiaGroup F P ≤ Gal K := hI.trans (Gal_anti hK)
  have IL : LocalInertiaGroup F P ≤ Gal L := hI.trans (Gal_anti hM)
  obtain ⟨m0, WK, dK, -⟩ := sub_data hP ov ow h IK
  obtain ⟨f0, WL', dL, -⟩ := sub_data hP ov ox hL IL
  set x₀ := pp F v P hP ov with hx₀
  set xK := pp K w P hP ow with hxK
  set xL := pp L x P hP ox with hxL
  set m := fd h w
  set f := fd hL x
  set g := Nat.gcd m f with hg
  have g0 : 0 < g := Nat.gcd_pos_of_pos_left _ m0
  let e : ℕ → G := fun j => Phi F P ^ (-(j : ℤ))
  have eW : ∀ j, e j ∈ WW F P := fun j => (deg_surj x₀ j).1
  have ed : ∀ j, deg F P (e j) = j := fun j => (deg_surj x₀ j).2
  have WD : ∀ {a}, a ∈ WW F P → a ∈ x₀.D := fun ha => (WeilDeligneTheory.weil.le x₀).2 ha
  choose r hr l hl erl using fun j => dis (e j) (WD (eW j)).2
  have sub : S ⊆ (Finset.range g).image fun j => plM M (r j • P) (WeilDeligneTheory.max_smul _ hP) := fun y hy => by
    obtain ⟨uy, uw⟩ := hS y hy
    have oY := (ptV M y).ov
    have o1 : (ptV M y).P.under (𝓞 L) = x.asIdeal := by rw [← uy]; exact under_eq_placeUnder_of_under oY
    have o2 : (ptV M y).P.under (𝓞 K) = w.asIdeal := by rw [← uw]; exact under_eq_placeUnder_of_under oY
    obtain ⟨a1, a2⟩ := WeilDeligneTheory.weil.mv xL (ptV M y) hM o1
    obtain ⟨b1, b2⟩ := WeilDeligneTheory.weil.mv xK (ptV M y) hK o2
    set l₀ := WeilDeligneTheory.mv xL (ptV M y)
    set r₀ := WeilDeligneTheory.mv xK (ptV M y)
    have a2' : (ptV M y).P = l₀ • P := a2
    have b2' : (ptV M y).P = r₀ • P := b2
    have a1' : l₀ ∈ Gal L := a1
    have b1' : r₀ ∈ Gal K := b1
    have dP : (l₀⁻¹ * r₀) • P = P := by rw [mul_smul, ← b2', a2', inv_smul_smul]
    have dF : l₀⁻¹ * r₀ ∈ Gal F := mul_mem (inv_mem (Gal_anti hL a1')) (Gal_anti h b1')
    obtain ⟨u, hu, hn⟩ := WeilDeligneTheory.weil.dense x₀ M inferInstance _ (dec_inf hP ov dP dF)
    have hu' : u ∈ WW F P := hu
    set n := u⁻¹ * (l₀⁻¹ * r₀) with hnd
    have uP : u • P = P := mem_Dec.1 (WD hu').1
    have nP : n • P = P := by rw [hnd, mul_smul, dP, inv_smul_eq_iff, uP]
    set c := deg F P u with hc
    have bez := Nat.gcd_eq_gcd_ab m f
    rw [← hg] at bez
    have g0' : (0 : ℤ) < g := by exact_mod_cast g0
    obtain ⟨j, hj, hjc⟩ : ∃ j : ℕ, j < g ∧ (j : ℤ) = c % g := by
      refine ⟨(c % g).toNat, ?_, Int.toNat_of_nonneg (Int.emod_nonneg _ g0'.ne')⟩
      have := Int.emod_lt_of_pos c g0'
      have h0 := Int.emod_nonneg c g0'.ne'
      omega
    set α := (c / g) * Nat.gcdA m f
    set β := (c / g) * Nat.gcdB m f
    have cd : c = j + m * α + f * β := by
      have := Int.emod_add_mul_ediv c g
      rw [← hjc] at this
      have e : (g : ℤ) * (c / g) = ((m : ℤ) * Nat.gcdA m f + (f : ℤ) * Nat.gcdB m f) * (c / g) := by rw [← bez]
      simp only [α, β]
      linear_combination e - this
    obtain ⟨kW, kd⟩ := deg_surj xK α
    obtain ⟨lW, ld⟩ := deg_surj xL β
    set uK := Phi K P ^ (-α) with huK
    set uL := Phi L P ^ (-β) with huL
    have kW' : uK ∈ WW K P := kW
    have lW' : uL ∈ WW L P := lW
    have kG : uK ∈ WW F P ⊓ Gal K := WK ▸ kW'
    have lG : uL ∈ WW F P ⊓ Gal L := WL' ▸ lW'
    have kd' : deg F P uK = m * α := by rw [dK _ kW']; congr 1
    have ld' : deg F P uL = f * β := by rw [dL _ lW']; congr 1
    set i := (uL * e j)⁻¹ * u * uK⁻¹ with hi
    have mulD : ∀ {a b}, a ∈ WW F P → b ∈ WW F P → deg F P (a * b) = deg F P a + deg F P b :=
      fun ha hb => WeilDeligneTheory.weil.mul x₀ _ ha _ hb
    have invD : ∀ {a}, a ∈ WW F P → deg F P a⁻¹ = -deg F P a := fun ha => deg_inv x₀ ha
    have iW : i ∈ WW F P := mul_mem (mul_mem (inv_mem (mul_mem lG.1 (eW j))) hu') (inv_mem kG.1)
    have id0 : deg F P i = 0 := by
      rw [hi, mulD (mul_mem (inv_mem (mul_mem lG.1 (eW j))) hu') (inv_mem kG.1),
        mulD (inv_mem (mul_mem lG.1 (eW j))) hu', invD (mul_mem lG.1 (eW j)), mulD lG.1 (eW j), invD kG.1, ed, kd', ld', ← hc, cd]
      ring
    have iI : i ∈ LocalInertiaGroup F P := (WeilDeligneTheory.weil.ker x₀ _ iW).1.1 id0
    have iM : i ∈ Gal M := hI iI
    have iK : i ∈ Gal K := Gal_anti hK iM
    have iP : i • P = P := mem_Dec.1 (WD iW).1
    have kP : uK • P = P := mem_Dec.1 (WD kG.1).1
    have nK : n ∈ Gal K := Gal_anti hK hn
    set r' := r₀ * n⁻¹ * uK⁻¹ * i⁻¹ with hr'
    have r'K : r' ∈ Gal K := mul_mem (mul_mem (mul_mem b1' (inv_mem nK)) (inv_mem kG.2)) (inv_mem iK)
    have r'e : r' = l₀ * uL * e j := by
      have : u = uL * e j * i * uK := by simp [hi, mul_assoc]
      have t : r₀ = l₀ * u * n := by simp [hnd, mul_assoc]
      calc r' = l₀ * u * uK⁻¹ * i⁻¹ := by rw [hr', t]; simp [mul_assoc]
        _ = _ := by rw [this]; simp [mul_assoc]
    have Py : (ptV M y).P = r' • P := by
      have t : r₀ = r' * (i * uK * n) := by simp [hr', mul_assoc]
      calc (ptV M y).P = r₀ • P := b2'
        _ = (r' * (i * uK * n)) • P := by rw [← t]
        _ = r' • i • uK • n • P := by simp only [mul_smul]
        _ = r' • P := by rw [nP, kP, iP]
    set μ := r' * (r j)⁻¹ with hμ
    have μK : μ ∈ Gal K := mul_mem r'K (inv_mem (hr j))
    have μL : μ ∈ Gal L := by
      have : μ = l₀ * uL * (l j)⁻¹ := by rw [hμ, r'e, erl j]; simp [mul_assoc]
      rw [this]; exact mul_mem (mul_mem a1' lG.2) (inv_mem (hl j))
    have μM : μ ∈ Gal M := dM ▸ Subgroup.mem_inf.2 ⟨μK, μL⟩
    have Py' : (ptV M y).P = μ • r j • P := by
      have t : μ * r j = r' := by simp [hμ]
      rw [← mul_smul, t]; exact Py
    refine Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, IsDedekindDomain.HeightOneSpectrum.ext ?_⟩
    rw [placeOfMaximal_asIdeal]
    exact (Same.under (k := M) ⟨μ, μM, Py'⟩).trans oY
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))
end x2
end TotallyRealFunctoriality
end
end
section
open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
namespace x2
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
variable {F K L M : Fld} [NumberField F] [NumberField K] [NumberField L] [NumberField M]

theorem exists_gal_mul_of_relfinrank_eq (h : F ≤ K) (hL : F ≤ L) (hM : L ≤ M) (dM : Gal M = Gal K ⊓ Gal L)
    (hr : L.relfinrank M = F.relfinrank K) : ∀ s ∈ Gal F, ∃ r ∈ Gal K, ∃ l ∈ Gal L, r = l * s := by
  obtain ⟨e1, n1⟩ := CharactersWithLocalConditions.relfinrank_eq h
  obtain ⟨e2, -⟩ := CharactersWithLocalConditions.relfinrank_eq hM
  let A : Subgroup (Gal F) := (Gal K).subgroupOf (Gal F)
  let C : Subgroup (Gal L) := (Gal M).subgroupOf (Gal L)
  have cA : Nat.card (Gal F ⧸ A) = F.relfinrank K := by rw [e1]; rfl
  have cC : Nat.card (Gal L ⧸ C) = F.relfinrank K := by rw [← hr, e2]; rfl
  have fin : Finite (Gal F ⧸ A) := Nat.finite_of_card_ne_zero (by rw [cA]; exact n1)
  let ι : Gal L →* Gal F := Subgroup.inclusion (Gal_anti hL)
  let ψ : Gal L ⧸ C → Gal F ⧸ A := Quotient.map' ι fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have t : ((a⁻¹ * b : Gal L) : G) ∈ Gal M := hab
    rw [dM] at t
    exact t.1
  have inj : Function.Injective ψ := fun a b => by
    induction a using QuotientGroup.induction_on with | H a =>
    induction b using QuotientGroup.induction_on with | H b =>
    intro e
    have e' := QuotientGroup.eq.1 e
    refine QuotientGroup.eq.2 ?_
    have t : ((a⁻¹ * b : Gal L) : G) ∈ Gal K := e'
    show ((a⁻¹ * b : Gal L) : G) ∈ Gal M
    rw [dM]
    exact ⟨t, (a⁻¹ * b : Gal L).2⟩
  have bij := inj.bijective_of_nat_card_le (by rw [cA, cC])
  intro s hs
  obtain ⟨b, hb⟩ := bij.2 (QuotientGroup.mk ⟨s, hs⟩)
  induction b using QuotientGroup.induction_on with | H b =>
  have e : ((ι b)⁻¹ * ⟨s, hs⟩ : Gal F) ∈ A := QuotientGroup.eq.1 hb
  exact ⟨(b : G)⁻¹ * s, e, (b : G)⁻¹, inv_mem b.2, rfl⟩

theorem unrIn_of {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k)
    (H : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → Ine P ⊓ Gal k ≤ Gal k') : UnrIn h v := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower k k' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine (BaseChangeAndInduction.Q.ramification_inertia_unramified_place h v).2 fun q hq => ?_
  obtain ⟨P, hP, rfl, e⟩ := BaseChangeAndInduction.Q.exists_max h hq
  exact (CharactersWithLocalConditions.dict k k' P).1.2 (by rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]; exact H P hP e)

theorem unr_sum {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} (u : UnrIn h v) :
    ∑ w ∈ BaseChangeAndInduction.ov h v, fd h w = k.relfinrank k' := by
  have := u
  rw [UnrIn, BaseChangeAndInduction.setOf_placeUnder_eq_placesOver₂, finsum_mem_coe_finset] at this
  exact this
theorem nat_mem {k : Fld} [NumberField k] {v : AutomorphicTensorProduct.Pl k} {P : Ideal Zb} (ho : P.under (𝓞 k) = v.asIdeal) {p : ℕ} :
    (p : Zb) ∈ P ↔ (p : 𝓞 k) ∈ v.asIdeal := by
  rw [← ho, Ideal.under_def, Ideal.mem_comap, map_natCast]
theorem ev_nat (k : Fld) [NumberField k] {n : ℕ} (n0 : n ≠ 0) : ∀ᶠ x : AutomorphicTensorProduct.Pl k in cofinite, (n : 𝓞 k) ∉ x.asIdeal := by
  rw [Filter.eventually_cofinite]
  have hn : Ideal.span {(n : 𝓞 k)} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast n0
  refine (Ideal.finite_factors hn).subset fun x hx => ?_
  simp only [Set.mem_setOf_eq, not_not] at hx
  exact Ideal.dvd_span_singleton.2 hx

theorem mackey (h : F ≤ K) (hL : F ≤ L) (hK : K ≤ M) (hM : L ≤ M) (eM : M = K ⊔ L) (hr : L.relfinrank M = F.relfinrank K) :
    ∀ᶠ x : AutomorphicTensorProduct.Pl L in cofinite, ∀ (t : Multiset ℂ) (s : AutomorphicTensorProduct.Pl K → Multiset ℂ), (∀ a ∈ t, a ≠ 0) →
      (∀ w ∈ BaseChangeAndInduction.ov h (und hL x), ∀ a ∈ s w, a ≠ 0) →
      eulerPolynomial₂ t = ∏ w ∈ BaseChangeAndInduction.ov h (und hL x), expand ℂ (fd h w) (eulerPolynomial₂ (s w)) →
      eulerPolynomial₂ (t.map (· ^ fd hL x)) = ∏ y ∈ BaseChangeAndInduction.ov hM x, expand ℂ (fd hM y) (eulerPolynomial₂ ((s (und hK y)).map (· ^ fd hK y))) := by
  have dM : Gal M = Gal K ⊓ Gal L := by rw [eM]; exact Gal_sup K L
  have dis := exists_gal_mul_of_relfinrank_eq h hL hM dM hr
  obtain ⟨n, n0, hn⟩ := ram_finite M
  filter_upwards [ev_nat L n0] with x hx t s ht hs e
  set v := und hL x with hv
  have good : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 F) = v.asIdeal → LocalInertiaGroup F P ≤ Gal M := fun P hP o g hg => by
    refine hn P (fun m => hx ?_) (Subgroup.mem_inf.1 hg).1
    have o1 := (ptV L x).ov
    have o2 : (ptV L x).P.under (𝓞 F) = v.asIdeal := under_eq_placeUnder_of_under o1
    exact (nat_mem o1).1 ((nat_mem o2).2 ((nat_mem o).1 m))
  have u1 : UnrIn h v := unrIn_of h v fun P hP o => (good P hP o).trans (Gal_anti hK)
  have u2 : UnrIn hM x := unrIn_of hM x fun P hP o g hg =>
    good P hP (under_eq_placeUnder_of_under o) (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, Gal_anti hL (Subgroup.mem_inf.1 hg).2⟩)
  have unds : ∀ y, und h (und hK y) = und hL (und hM y) := fun y =>
    (BaseChangeAndInduction.placeUnder_trans₂ h hK y).symm.trans (BaseChangeAndInduction.placeUnder_trans₂ hL hM y)
  have maps : ∀ y ∈ BaseChangeAndInduction.ov hM x, und hK y ∈ BaseChangeAndInduction.ov h v := fun y hy =>
    BaseChangeAndInduction.mem_placesOver₆.2 ((unds y).trans (by rw [BaseChangeAndInduction.mem_placesOver₆.1 hy]))
  let Yw : AutomorphicTensorProduct.Pl K → Finset (AutomorphicTensorProduct.Pl M) := fun w => (BaseChangeAndInduction.ov hM x).filter fun y => und hK y = w
  have ox0 : (ptV L x).P.under (𝓞 L) = x.asIdeal := (ptV L x).ov
  have ov0 : (ptV L x).P.under (𝓞 F) = v.asIdeal := under_eq_placeUnder_of_under ox0
  have f0 : 0 < fd hL x := (sub_data (ptV L x).max ov0 ox0 hL ((good _ (ptV L x).max ov0).trans (Gal_anti hM))).1
  have m0 : ∀ w ∈ BaseChangeAndInduction.ov h v, 0 < fd h w := fun w hw => by
    have ow : (ptV K w).P.under (𝓞 K) = w.asIdeal := (ptV K w).ov
    have ov : (ptV K w).P.under (𝓞 F) = v.asIdeal := by rw [← BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact under_eq_placeUnder_of_under ow
    exact (sub_data (ptV K w).max ov ow h ((good _ (ptV K w).max ov).trans (Gal_anti hK))).1
  have pts : ∀ y w, y ∈ Yw w → (ptV M y).P.under (𝓞 K) = w.asIdeal ∧ (ptV M y).P.under (𝓞 L) = x.asIdeal ∧
      (ptV M y).P.under (𝓞 F) = v.asIdeal := fun y w hy => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    have oy : (ptV M y).P.under (𝓞 M) = y.asIdeal := (ptV M y).ov
    have a : (ptV M y).P.under (𝓞 L) = x.asIdeal := by rw [← BaseChangeAndInduction.mem_placesOver₆.1 h1]; exact under_eq_placeUnder_of_under oy
    exact ⟨by rw [← h2]; exact under_eq_placeUnder_of_under oy, a, under_eq_placeUnder_of_under a⟩
  have val : ∀ w, ∀ y ∈ Yw w, fd hM y = fd h w / Nat.gcd (fd h w) (fd hL x) ∧ fd hK y = fd hL x / Nat.gcd (fd h w) (fd hL x) :=
    fun w y hy => by
      obtain ⟨a, b, c⟩ := pts y w hy
      exact fd_lcm h hL hK hM (ptV M y).max c a b (ptV M y).ov dM (good _ (ptV M y).max c)
  have cle : ∀ w, (Yw w).card ≤ Nat.gcd (fd h w) (fd hL x) := fun w => by
    rcases (Yw w).eq_empty_or_nonempty with e0 | ⟨y, hy⟩
    · rw [e0]; simp
    · obtain ⟨a, b, c⟩ := pts y w hy
      exact card_le h hL hK hM (ptV M y).max c a b dM dis (good _ (ptV M y).max c) _ fun y' hy' => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy'
        exact ⟨BaseChangeAndInduction.mem_placesOver₆.1 h1, h2⟩
  have sum1 : ∑ w ∈ BaseChangeAndInduction.ov h v, (Yw w).card * (fd h w / Nat.gcd (fd h w) (fd hL x)) = ∑ w ∈ BaseChangeAndInduction.ov h v, fd h w := by
    rw [unr_sum u1, ← hr, ← unr_sum u2, ← Finset.sum_fiberwise_of_maps_to maps]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => by rw [one_mul, (val w y hy).1]
  have gm : ∀ w, Nat.gcd (fd h w) (fd hL x) * (fd h w / Nat.gcd (fd h w) (fd hL x)) = fd h w := fun w =>
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ceq : ∀ w ∈ BaseChangeAndInduction.ov h v, (Yw w).card = Nat.gcd (fd h w) (fd hL x) := fun w hw => by
    have le : ∀ w ∈ BaseChangeAndInduction.ov h v, (Yw w).card * (fd h w / Nat.gcd (fd h w) (fd hL x)) ≤ fd h w := fun w _ => by
      conv_rhs => rw [← gm w]
      exact Nat.mul_le_mul_right _ (cle w)
    have e1 := (Finset.sum_eq_sum_iff_of_le le).1 sum1 w hw
    have a0 : 0 < fd h w / Nat.gcd (fd h w) (fd hL x) := Nat.pos_of_ne_zero fun e0 => by
      have := gm w
      rw [e0, mul_zero] at this
      exact (m0 w hw).ne this
    conv_rhs at e1 => rw [← gm w]
    exact Nat.eq_of_mul_eq_mul_right a0 e1
  rw [eulP_map_pow_eq_prod_expand_mackey _ s _ m0 hs t ht f0 e, ← Finset.prod_fiberwise_of_maps_to maps]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [← ceq w hw, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [(val w y hy).1, (val w y hy).2, (Finset.mem_filter.1 hy).2, ceq w hw]
end x2
end TotallyRealFunctoriality
end
end
