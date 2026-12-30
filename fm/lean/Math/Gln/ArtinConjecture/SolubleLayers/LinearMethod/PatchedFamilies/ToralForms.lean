import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.ToralWeilDeligne
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.EpsilonFactorTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.BaseChangeEulerRoots
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TwistParameter
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.InducedUnramified
noncomputable section
namespace ArtinSoluble.L.PatchedFamilies
open Fam Z.Form Z.Form.FC Polynomial
open Z (Form IsPadicAvatar₂ resDeg)
open LocalCorrespondence.LF (deg)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {π π₁ : Form} {v : QPlace}
namespace Tor
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem exists_weil [IsIso B] {K : IntermediateField ℚ Qb} [NumberField K] (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (v) {w} (e : w = C.Zeta.pl K v) :
    ∃ θ : (LocalCorrespondence.lf w).W → GQ, (∀ u, θ u ∈ C.Zeta.grp K) ∧ (∀ s ∈ v.I, s ∈ C.Zeta.grp K → ∃ u, deg u = 0 ∧ θ u = s) ∧
      ∀ χ (η : AutomorphicRepresentationsGL.Hecke K), HasWt B (C.Zeta.grp K) χ 0 → IsPadicAvatar₂ B.ι η χ → ∀ u, χ (θ u) = B.ι (η.loc w (a (LocalCorrespondence.lf w) u)) := by
  subst e
  let x := Z.PadicHeckeCharacter.pt K v
  obtain ⟨⟨_, c, tp, ι, p1, p2, θ, p3, dg, p5, p6⟩, e, e'⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf x.v) x (.refl _) ⟨fun _ => rfl, rfl⟩
  dsimp only at e; subst e
  dsimp only at e'; subst e'
  obtain ⟨mA, -⟩ := LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r L _ ⟨_, _, tp, ι, p1, p2, θ, p3, dg, p5, p6⟩
  have k (u) : WeilDeligneTheory.weilReciprocityMap x (θ u) = a (LocalCorrespondence.lf x.v) u := Units.ext (mA u).symm
  refine ⟨fun u => (θ u).1, fun u => Z.PadicHeckeCharacter.mem_grp (θ u), fun s i g => ?_,
    fun χ η wt av u => (FamilyFunctionalEquation.recip_eq wt av (θ u)).trans (congrArg (fun z => B.ι (η.loc (C.Zeta.pl K v) z)) (k u))⟩
  obtain ⟨u, hu⟩ := θ.surjective ⟨s, WeilDeligneTheory.localInertiaGroup_le_weilGroup (k := K) (P := v.ideal) ⟨i, g⟩⟩
  exact ⟨u, (dg u).symm.trans (by rw [hu]; exact WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup (k := K) (P := v.ideal) ⟨i, g⟩), congrArg Subtype.val hu⟩

theorem deg_le (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {P} (hP : π.IsCusp P) (w) : (π.euler w).natDegree ≤ Module.finrank ℂ (r _ _ (TwistParameter.irr P w)).inertiaInvariantsKerMonodromy :=
  (FC.exists_frob (LocalCorrespondence.lf w)).elim fun _ h => Tor.natDegree_le (((TwistParameter.par_iff L hP).2 (iso_refl _)).eval_euler h)

set_option maxHeartbeats 1000000 in
theorem finrank_invariants_twist_le_finrank_eigenspace (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {K : IntermediateField ℚ Qb} [NumberField K] {n} (P : AutomorphicRepresentationsGL.Cusp K (Fin n)) (η y w) :
    Module.finrank ℂ (r _ _ (TwistParameter.irr (P.tw (FC.unit η y)) w)).inertiaInvariantsKerMonodromy ≤ Module.finrank ℂ (eig (r _ _ (TwistParameter.irr P w)) fun u => η.loc w (a (LocalCorrespondence.lf w) u.1)) := by
  obtain ⟨Y, hN, hY⟩ := TwistParameter.tw P w L (FC.unit η y)
  have e (z) (h : ‖z.1‖ = 1) : ((FC.unit η y).loc w z : ℂ) = η.loc w z := by rw [FC.unit_loc, h, Complex.ofReal_one, Complex.one_cpow, mul_one]
  have k {x} {U V : LocalCorrespondence.WD x n} (c d : x.W → ℂˣ) (hN : U.N * Y.1 = Y.1 * V.N) (hY : ∀ u, U.ρ u * Y.1 = (d u : ℂ) • (Y.1 * V.ρ u))
      (e : ∀ u, ‖(a x u).1‖ = 1 → (d u : ℂ) = c u) : Module.finrank ℂ U.inertiaInvariantsKerMonodromy ≤ Module.finrank ℂ (eig V fun u => c u.1) :=
    finrank_le Y (fun _ => Units.ne_zero _) hN fun u => by rw [hY, e _ (by rw [(L.1 _).2.1, u.2, zpow_zero])]
  exact k (fun u => η.loc w (a (LocalCorrespondence.lf w) u)) (fun u => (FC.unit η y).loc w (a (LocalCorrespondence.lf w) u)) hN hY fun u => e (a (LocalCorrespondence.lf w) u)

theorem twist_deg (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {P χ} {η : AutomorphicRepresentationsGL.Hecke π.K} (hP : π.IsCusp P) (av : IsPadicAvatar₂ B.ι η χ) (t : π.IsTwist B.ι χ π₁) (v) :
    (π₁.euler (π₁.pl v)).natDegree ≤ Module.finrank ℂ (eig (r _ _ (TwistParameter.irr P (π.pl v))) fun u => η.loc (π.pl v) (a (LocalCorrespondence.lf (π.pl v)) u.1)) := by
  obtain ⟨K, φ, x, o, s, k, i⟩ := π₁
  obtain rfl : K = π.K := (InfiniteGalois.fixedField_fixingSubgroup K).symm.trans
    ((congrArg IntermediateField.fixedField t.field).trans (InfiniteGalois.fixedField_fixingSubgroup π.K))
  obtain ⟨P', hQ⟩ := exists_isCusp ⟨π.K, φ, x, o, s, k, i⟩
  obtain ⟨hn, eq⟩ := t.cusp hP av hQ
  obtain ⟨n, _⟩ := φ
  obtain rfl : π.f.n = n := hn
  obtain rfl := eq_of_heq eq
  have k (w : RamanujanSelberg.Pl π.K) := (deg_le L hQ w).trans (finrank_invariants_twist_le_finrank_eigenspace L P η (x - π.x) w)
  exact k (π.pl v)

set_option maxHeartbeats 800000 in
theorem card_le {G G₁ : Subgroup GQ} (le : G₁ ≤ G) {I : Type} [Fintype I] {α : I → GQ → ℂ_[p]} {β : GQ → ℂ_[p]}
    (ch : ∀ i, Z.IsChar G .univ (α i)) (one : ∀ i, ∀ g ∈ G₁, α i g = 1) (inj : ∀ i j, i ≠ j → ∃ g ∈ G, α i g ≠ α j g)
    (ine : ∀ i, ∀ g ∈ v.I, g ∈ G → α i g = β g) {s : Finset QPlace} (hs : ∀ w ∈ s, ∃ g ∈ G, g • v = w)
    (cov : ∀ g ∈ G, ∃ w ∈ s, ∃ h ∈ G₁, h • w = g • v) {f} (hf : resDeg G₁ v = resDeg G v * f) (ne : resDeg G₁ v ≠ 0) :
    Fintype.card I ≤ s.card * f := by
  rw [hf, mul_ne_zero_iff] at ne
  obtain rfl : (v.D ⊓ G₁ ⊔ v.I).relIndex (v.D ⊓ G ⊔ v.I) = f := mul_left_cancel₀ ne.1
    ((mul_comm ..).trans ((Subgroup.relIndex_mul_relIndex _ _ _ (by gcongr) (sup_le inf_le_left v.I_le_D)).trans hf))
  let N := (v.D ⊓ G₁ ⊔ v.I).subgroupOf (v.D ⊓ G)
  have := N.fintypeOfIndexNeZero (mt (Subgroup.relIndex_eq_zero_of_le_right le_sup_left) ne.2)
  choose! t tG tv using hs
  have li := (linearIndependent_monoidHom G ℂ_[p]).comp (fun i => ⟨⟨(α i ·), (ch i).one⟩, fun a b => (ch i).mul _ a.2 _ b.2⟩)
    fun i j e => by_contra fun n => (inj i j n).elim fun g h => h.2 (DFunLike.congr_fun e ⟨g, h.1⟩)
  have key (g : G) : ∃ (x : s × _ ⧸ N) (c : ℂ_[p]), ∀ j, c * α j (t x.1 * x.2.out) = α j g := by
    obtain ⟨w, hw, h, hh, e⟩ := cov g g.2
    let d : ↥(v.D ⊓ G) := ⟨(h * t w)⁻¹ * g, QPlace.mem_D.2 (by rw [mul_smul, inv_smul_eq_iff, mul_smul, tv w hw, e]),
      G.mul_mem (inv_mem (mul_mem (le hh) (tG w hw))) g.2⟩
    refine ⟨(⟨w, hw⟩, d), ?_⟩
    have k := QuotientGroup.eq.1 (QuotientGroup.out_eq' (d : _ ⧸ N))
    dsimp only
    generalize (d : _ ⧸ N).out = q at k
    obtain ⟨i, hi, m⟩ := (Z.mem_inf_sup v.I_le_D (fun _ a _ b => v.conj_mem_I a b) (q⁻¹ * d).2.1).1 k
    have iG : i⁻¹ ∈ G := inv_mem ((G.mul_mem_cancel_left (q⁻¹ * d).2.2).1 (le m))
    have qG := G.mul_mem (tG w hw) q.2.2
    refine ⟨β i⁻¹, fun j => ?_⟩
    rw [show g.1 = h * (t w * q) * ((q⁻¹ * d).1 * i * i⁻¹) by simp [d, mul_assoc], (ch j).mul _ (mul_mem (le hh) qG) _ (mul_mem (le m) iG),
      (ch j).mul _ (le hh) _ qG, (ch j).mul _ (le m) _ iG, one j _ hh, one j _ m, ine j _ (inv_mem hi) iG]
    ring
  choose x c e using key
  have : LinearIndependent ℂ_[p] fun j (x : s × _ ⧸ N) => α j (t x.1 * x.2.out) :=
    .of_comp (LinearMap.pi fun g => c g • LinearMap.proj (φ := fun _ => ℂ_[p]) (x g)) (by convert li using 1 <;> first | exact funext₂ fun j g => e g j | rfl)
  refine this.fintype_card_le_finrank.trans ?_
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_eq_nat_card]
  exact Nat.mul_le_mul_left _ (Subgroup.relIndex_le_of_le_right le_sup_left ne.2)

end Tor

end ArtinSoluble.L.PatchedFamilies
