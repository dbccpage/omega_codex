import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DimensionShifting.InducedModule
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits
namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

open Topology

variable {p N : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] {S : Set (Pl K)} {J J' : Subgroup (GA K N)}

theorem typed_mul {U : Subgroup (GA K N)} {W : Rep.{0} R J} (hJ : IsCompactOpenSubgroupAt S J) {f : GA K N → W} (m : f ∈ coef S U (typedJ S J W))
    (a : GA K N) (j : J) : f (a * j) = W.ρ j⁻¹ (f a) := by
  have k := (m.1 (a * (part S a)⁻¹)).1 a j
  have e1 : a * (part S a)⁻¹ * part S (a * (j : GA K N)) = a * (j : GA K N) := by rw [map_mul, hJ.at_ _ j.2]; group
  have e2 : a * (part S a)⁻¹ * part S a = a := by group
  dsimp only at k
  rwa [e1, e2] at k

theorem mul_mem_alive (X : Side p K) {A : Set (Pos K)} (hA : A = ∅ ∨ A = .univ) (s : List (SubspaceFlagVertex K N)) {a : GA K N} (b : GA K N)
    (h : a ∈ X.alive A s) : a * b ∈ X.alive A s := by
  intro F sh
  rcases h F sh with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · rcases hA with rfl | rfl
    · exact h.elim
    · exact .inr (.inr trivial)

theorem part_off (a : GA K N) : part S (part Sᶜ a) = 1 := by simp [part_part, Lc.part_empty]

theorem part_compl_of_at (hJ : IsCompactOpenSubgroupAt S J) (j : J) : part Sᶜ (j : GA K N) = 1 := by
  rw [← hJ.at_ _ j.2, part_part, Set.inter_comm, Set.inter_compl_self, Lc.part_empty]

theorem comm_off (hJ : IsCompactOpenSubgroupAt S J) (j : J) (u : GA K N) : part Sᶜ u * (j : GA K N) = j * part Sᶜ u := by
  rw [← hJ.at_ _ j.2]
  exact Lc.ga_ext fun v => by by_cases hv : v ∈ S <;> simp [hv]

theorem rho_inv_rho {H : Type} [Group H] (W : Rep.{0} R H) (g : H) (w : W) : W.ρ g⁻¹ (W.ρ g w) = w := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem rho_rho_inv {H : Type} [Group H] (W : Rep.{0} R H) (g : H) (w : W) : W.ρ g (W.ρ g⁻¹ w) = w := by
  simpa only [inv_inv] using rho_inv_rho W g⁻¹ w



section Shapiro
variable (le : J' ≤ J) (W : Rep.{0} R J)

theorem smul_mk' (j k : J) : j • (k : J ⧸ J'.subgroupOf J) = ((j * k : J) : J ⧸ J'.subgroupOf J) := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul]

theorem smul_one_of_mem {k : J} (hk : (k : GA K N) ∈ J') : k • ((1 : J) : J ⧸ J'.subgroupOf J) = ((1 : J) : J ⧸ J'.subgroupOf J) := by
  rw [smul_mk', mul_one, QuotientGroup.eq, mul_one]
  exact inv_mem (Subgroup.mem_subgroupOf.2 hk)

theorem out_smul_one (q : J ⧸ J'.subgroupOf J) : q.out • ((1 : J) : J ⧸ J'.subgroupOf J) = q := by
  rw [smul_mk', mul_one, QuotientGroup.out_eq']

theorem out_one_mem : ((((1 : J) : J ⧸ J'.subgroupOf J)).out : GA K N) ∈ J' := by
  have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : J) : J ⧸ J'.subgroupOf J))
  rw [mul_one] at h
  exact Subgroup.mem_subgroupOf.1 (by simpa using inv_mem h)

def ev1 (J' : Subgroup (GA K N)) (W : Rep.{0} R J) : (J ⧸ J'.subgroupOf J → W) →ₗ[R] W := LinearMap.proj ((1 : J) : J ⧸ J'.subgroupOf J)

theorem ev_typed : ∀ f ∈ typedJ S J (inducedModule₃ (J'.subgroupOf J) W), (fun a => ev1 J' W (f a)) ∈ typedJ S J' (restrictToSubgroupModule le W) := by
  rintro f ⟨hf, C, hC, z⟩
  refine ⟨fun a j' => ?_, C, hC, fun a h => by show ev1 J' W (f a) = 0; rw [z a h, map_zero]⟩
  have k := congrFun (hf a (Subgroup.inclusion le j')) ((1 : J) : J ⧸ J'.subgroupOf J)
  simp only [indRho_apply, inv_inv] at k
  rw [smul_one_of_mem (k := Subgroup.inclusion le j') j'.2] at k
  exact k

def shapiroMap₂ (J' : Subgroup (GA K N)) (W : Rep.{0} R J) (F : GA K N → W) (a : GA K N) (q : J ⧸ J'.subgroupOf J) : W := W.ρ q.out (F (a * (q.out : J)))

theorem ev1_shapiroMap (hJ' : IsCompactOpenSubgroupAt S J') {F : GA K N → W} (m : F ∈ coef S (cong p K N) (typedJ S J' (restrictToSubgroupModule le W))) :
    (fun a => ev1 J' W (shapiroMap₂ J' W F a)) = F := by
  funext a
  have k := typed_mul hJ' m a ⟨_, out_one_mem (J := J)⟩
  simp only [ev1, LinearMap.coe_proj, Function.eval, shapiroMap₂]
  change W.ρ _ (F (a * ((((1 : J) : J ⧸ J'.subgroupOf J)).out : GA K N))) = F a
  rw [k]
  exact rho_rho_inv W _ _

theorem shapiroMap_mem_coef [Finite (J ⧸ J'.subgroupOf J)] (hJ : IsCompactOpenSubgroupAt S J) (hJ' : IsCompactOpenSubgroupAt S J') {F : GA K N → W}
    (m : F ∈ coef S (cong p K N) (typedJ S J' (restrictToSubgroupModule le W))) :
    shapiroMap₂ J' W F ∈ coef S (cong p K N) (typedJ S J (inducedModule₃ (J'.subgroupOf J) W)) := by
  have Fm := typed_mul hJ' m
  obtain ⟨h1, h2, h3, C, hC, h4⟩ := m
  refine ⟨fun x => ⟨fun b j => ?_, ?_⟩, fun u hu a => ?_, h3.mono fun x e a => ?_, C, hC, fun a ha => ?_⟩
  · funext q
    simp only [shapiroMap₂, indRho_apply, inv_inv]
    obtain ⟨l, hl, eo⟩ : ∃ l : J, (l : GA K N) ∈ J' ∧ (j • q).out = j * q.out * l := by
      refine ⟨(j * q.out)⁻¹ * (j • q).out, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 ?_), by group⟩
      rw [QuotientGroup.out_eq', ← smul_mk', QuotientGroup.out_eq']
    rw [eo]
    have key := Fm (x * part S b * ((j * q.out : J) : GA K N)) ⟨l, hl⟩
    have e1 : x * part S (b * (j : GA K N)) * (q.out : GA K N) = x * part S b * ((j * q.out : J) : GA K N) := by
      rw [map_mul, hJ.at_ _ j.2]; simp [mul_assoc]
    have e2 : x * part S b * ((j * q.out * l : J) : GA K N) = x * part S b * ((j * q.out : J) : GA K N) * (l : GA K N) := by
      simp [mul_assoc]
    rw [e1, e2, key]
    change W.ρ q.out _ = W.ρ j⁻¹ (W.ρ (j * q.out * l) (W.ρ l⁻¹ _))
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, rho_rho_inv, rho_inv_rho]
  · obtain ⟨Cx, hCx, zx⟩ := (h1 x).2
    refine ⟨⋃ q : J ⧸ J'.subgroupOf J, (· * ((q.out : J) : GA K N)⁻¹) '' Cx,
      isCompact_iUnion fun q => hCx.image (continuous_mul_const _), fun b hb => funext fun q => ?_⟩
    have : part S (b * (q.out : GA K N)) ∉ Cx := by
      intro h
      apply hb
      refine Set.mem_iUnion.2 ⟨q, _, h, ?_⟩
      rw [map_mul, hJ.at_ _ q.out.2]; simp
    have z := zx _ this
    dsimp only at z
    simp only [shapiroMap₂]
    rw [show x * part S b * (q.out : GA K N) = x * part S (b * (q.out : GA K N)) by rw [map_mul, hJ.at_ _ q.out.2, mul_assoc], z, map_zero]
    rfl
  · funext q
    simp only [shapiroMap₂]
    rw [mul_assoc, comm_off hJ, ← mul_assoc, h2 u hu]
  · funext q
    simp only [shapiroMap₂]
    rw [mul_assoc, e]
  · funext q
    simp only [shapiroMap₂]
    rw [h4 _ (by rwa [map_mul, part_compl_of_at hJ, mul_one]), map_zero]
    rfl

theorem mem_vanish_of_ev1_mem_vanish_via_shapiro (X : Side p K) {A : Set (Pos K)} (hA : A = ∅ ∨ A = .univ) (hJ : IsCompactOpenSubgroupAt S J) {U : Subgroup (GA K N)}
    (s : List (SubspaceFlagVertex K N)) {f : GA K N → J ⧸ J'.subgroupOf J → W} (m : f ∈ coef S U (typedJ S J (inducedModule₃ (J'.subgroupOf J) W)))
    (z : (fun a => ev1 J' W (f a)) ∈ vanish R W (X.alive A s)) : f ∈ vanish R (J ⧸ J'.subgroupOf J → W) (X.alive A s) := by
  intro a ha
  funext q
  have k := congrFun (typed_mul hJ m a q.out) ((1 : J) : J ⧸ J'.subgroupOf J)
  simp only [indRho_apply, inv_inv, out_smul_one] at k
  have z' := z _ (mul_mem_alive X hA s (q.out : GA K N) ha)
  simp only [ev1, LinearMap.coe_proj, Function.eval] at z'
  rw [k] at z'
  rw [Pi.zero_apply, ← rho_rho_inv W q.out (f a q), z', map_zero]

end Shapiro

end ArtinAllFieldsProofs.NeatLevelResolution
