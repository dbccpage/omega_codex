import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.HeisenbergGroup
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.SphericalCocycles
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.ContinuousMeasures
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open PerfectRings PerfectRings.Meas
open ArtinSoluble.Z.K (cob cob_apply map_cob)
variable {p : ℕ} [hp : Fact p.Prime] {E 𝔞 𝔟 k J : Type} [Field E] [CharZero E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [AddCommGroup 𝔞] [Module E 𝔞] [TopologicalSpace 𝔞] [Tate 𝔞] [ContinuousConstSMul E 𝔞] [One 𝔞]
  [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [Tate 𝔟] [ContinuousConstSMul E 𝔟] [One 𝔟] [Fintype J] [DecidableEq J]
  [PerfectRing k p] [Algebra (ZMod p) k] {ω : GL J E →* k} {n : ℕ}

theorem closed_of_perfect {A : Type} [CommRing A] [Algebra k A] [Mean p A] (e : ∀ v : Fin p → A, mean v ^ p = ∏ i, v i) {B : Subalgebra k A}
    (h : ∀ {f}, f ^ p ∈ B → f ∈ B) : MeanClosed p (B : Set A) := ⟨fun v m => h (e v ▸ prod_mem fun i _ => m i)⟩

theorem mean_pow_pi {X A : Type} [CommRing A] [CharP A p] [PerfectRing A p] (v : Fin p → X → A) : mean v ^ p = ∏ i, v i := by ext; simp [mean_pow]

variable (k) in
def SchwartzSubmodule₂.cast {Y : Type} [TopologicalSpace Y] {O : Set Y} (c : k) : SchwartzSubmodule₂ (ZMod p) (ZMod p) O →+ SchwartzSubmodule₂ k k O := ((scMul k k O p).flip c).toAddMonoidHom

@[simp] theorem SchwartzSubmodule₂.cast_val {Y : Type} [TopologicalSpace Y] {O : Set Y} (c : k) (f : SchwartzSubmodule₂ (ZMod p) (ZMod p) O) : (SchwartzSubmodule₂.cast k c f).1 = fun y => f.1 y • c := rfl

variable [PerfectRing (Meas (J → 𝔟) k) p] [PerfectRing (PseudoMeasure (J → 𝔟) k) p]

theorem measRep_mean (a : Heis E 𝔟 k J) : IsMean p (measRep a) := (IsMean₂.mul.right _).comp (.hom a.g.measureAlgHom)

theorem cube_means : (cube 𝔟 ω).Means p := ⟨by dsimp only [heisRep]; exact mulRep_mean,
  fun a => (smul_mean₂.right (ω _)).comp ((IsMean₂.mul.right (ps (a.c.1 • δ k (line 𝔟 a.u 1)))).comp (.hom (Sym.aut a.g))),
  opt_closed bot_closed fun _ => closed_of_perfect mean_pow lam_perfect⟩

theorem CompactlySupportedMeasureFamilies.isSch_evaluation (f : CompactlySupportedMeasureFamilies (J → 𝔟) k) {ψ} (c : Continuous ψ) : IsSch (f.1 · ψ) := ⟨f.2.1.1 ψ c, f.2.2.comp_left (g := fun m : Meas _ k => m ψ) rfl⟩

def ccRep : Representation k (Heis E 𝔟 k J) (CompactlySupportedMeasureFamilies (J → 𝔟) k) :=
  (funRep ((affAct 𝔟).comp Heis.heisenbergToAffineSnd) measRep).subrepresentation _ fun a f ⟨⟨w, C, c, o⟩, s⟩ => by
    refine ⟨⟨fun ψ h => ?_, _, c.image (affAct 𝔟 (Heis.heisenbergToAffineFst a)).continuous, fun l ψ h z => ?_⟩,
      (s.comp_homeomorph (affAct 𝔟 (Heis.heisenbergToAffineSnd a)).symm).comp_left (g := measRep a) (map_zero _)⟩ <;> simp only [funRep_apply, measRep_apply _ _ h]
    · exact continuous_const.mul ((w _ (by fun_prop)).comp (Homeomorph.continuous _))
    · exact mul_eq_zero_of_right _ (o _ _ (by fun_prop) fun y m => mul_eq_zero_of_left (z _ ⟨y, m, rfl⟩) _)

theorem sc_le_cc : SchwartzSubmodule₂ k (Meas (J → 𝔟) k) .univ ≤ CompactlySupportedMeasureFamilies (J → 𝔟) k := fun f ⟨l, s, _⟩ => by
  choose C c o using Meas.supp (U := J → 𝔟) (k := k)
  exact ⟨⟨fun ψ _ => (l.comp (· ψ)).continuous, _, (OrientedSphereDiagram.finite_range l s).isCompact_biUnion fun m _ => c m,
    fun x => (o _).mono (Set.subset_biUnion_of_mem (Set.mem_range_self x))⟩, s⟩

def dirac : SchwartzSubmodule₂ k k (.univ : Set (J → 𝔟)) →+ CompactlySupportedMeasureFamilies (J → 𝔟) k := .mk' (fun f => ⟨fun l => f.1 l • δ k l,
  ⟨fun ψ c => by simp only [Meas.smul_apply, δ_apply c]; exact f.2.1.continuous.mul c, _, f.2.2.1, fun l ψ c z => by
    simp only [Meas.smul_apply, δ_apply c, mul_eq_zero]; exact or_iff_not_imp_left.2 fun n => z l (subset_tsupport _ n)⟩,
  f.2.2.1.mono fun l => mt fun e => by simp [e]⟩) fun _ _ => Subtype.ext (funext fun _ => add_smul _ _ _)

variable [StableData p] [Stable p] {L : Pic p (GL J E)} {tr} (ht : IsTr (𝔟 := 𝔟) ω (Fintype.card J) tr) (tw : IsTwist k 𝔟 L)
include ht tw

theorem IsTr.spherical : (schwartzBarResolution p (affAct (r := .id _) 𝔟) .univ).Spherical (chr p (ω.comp TwistedAffineMap.lin)) (Pic.comap TwistedAffineMap.lin L) (Fintype.card J)
    fun _ s f => tr s (SchwartzSubmodule₂.cast k 1 f).1 := by
  refine tw ω _ ⟨⟨fun _ _ _ _ _ _ _ => by simp only [map_add, Submodule.coe_add], fun _ _ _ f _ (e : f = 0) => by simp only [e, map_zero, Submodule.coe_zero],
    fun (a : TwistedAffineMap _) s _ f _ => (ht.eqv a s _ (isSch _)).trans (congrArg (ω a.γ * tr s ·) (funext fun l => ?_))⟩, fun _ s _ _ _ => ht.closed s _ (isSch _)⟩ ?_
  · exact congrArg (f.1 · • (1 : k)) ((affAct 𝔟 a).symm_apply_apply l)
  · obtain ⟨t, U, te, per, ne⟩ := ht.ne
    have m := OrientedSphereDiagram.indicator_mem_schwartz (k := ZMod p) te.1 te.2
    refine ⟨t, ⟨_, m.1, m.2, by simp⟩, fun i l => by simp [affAct_apply, add_comm _ l, Set.indicator_apply, per], ?_⟩
    simp only [SchwartzSubmodule₂.cast_val]
    rwa [show (fun y => U.indicator (M := ZMod p) 1 y • (1 : k)) = U.indicator 1 by ext; simp [Set.indicator_apply]]

variable (ge : ∃ s : Finset (J → 𝔟), Generates s ∧ ∀ u ∈ s, ∃ v : J → E, line 𝔟 v 1 = u)
include ge

theorem IsTr.exists_integral [MeanClosed p (CompactlySupportedMeasureFamilies (J → 𝔟) k : Set ((J → 𝔟) → Meas (J → 𝔟) k))] :
    ∃ I, (plain ccRep (tws (ω.comp Heis.lin) (measRep (𝔟 := 𝔟)))).IsSph (Pic.comap Heis.lin L) (Fintype.card J) I ∧
      ∀ s f ψ, Continuous ψ → I s f ψ = tr (s.map (Heis.heisenbergToAffineSnd ·.1)) (f.1 · ψ) := by
  have : ∀ (s : List (Heis E 𝔟 k J × Unit)) (f : CompactlySupportedMeasureFamilies (J → 𝔟) k), ∃ I : Meas (J → 𝔟) k, ∀ ψ, Continuous ψ → I ψ = tr (s.map (Heis.heisenbergToAffineSnd ·.1)) (f.1 · ψ) :=
    fun s f => ⟨_, fun _ => of_apply ⟨by simp [int_add, int_mul], f.2.1.2.imp fun C h => ⟨h.1, fun ψ c z => by simp [h.2 _ ψ c z, int_zero]⟩⟩⟩
  choose I hI using this
  let σ := tws (ω.comp Heis.lin) (measRep (𝔟 := 𝔟))
  have mσ (a : _) : IsMean p (σ a) := (smul_mean₂.right (ω _)).comp (measRep_mean a)
  let w := (affAct 𝔟).comp (Heis.heisenbergToAffineSnd (E := E) (𝔟 := 𝔟) (k := k) (J := J))
  have m₀ := plain_means (p := p) (ρ := scRep w (.trivial (ZMod p) _ (ZMod p)) .univ)
    (σ := (Algebra.lmul (ZMod p) k : k →* Module.End (ZMod p) k).comp (ω.comp Heis.lin)) (fun _ => scRep_mean .id) fun _ => IsMean₂.mul.right (ω _)
  have s₀ := (ht.spherical tw).pull (E := schwartzBarResolution p w .univ) (w := Heis.heisenbergToAffineSnd.toFunctor) (π := Heis.heisenbergToAffineSnd)
    (.strict (fun _ f => f) (fun _ _ => rfl) (fun _ _ _ _ => id) (fun _ _ _ _ _ => id) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => .id)
  rw [← OrientedSphereDiagram.comap_comp] at s₀
  let μ := scMul k (Meas (J → 𝔟) k) (.univ : Set (J → 𝔟)) p
  have te : IsTensorProduct μ.flip := .of_equiv (TensorProduct.comm _ _ _ ≪≫ₗ (scMul_tensor : IsTensorProduct μ).equiv) fun _ _ => rfl
  obtain ⟨z, s₁, ez⟩ := (m₀.of_plain (L := Pic.comap Heis.lin L) (fun _ _ => trivial) s₀).tensor (Y := plain (scRep w measRep .univ) σ)
    (plain_means (fun a => scRep_mean (measRep_mean a)) mσ) rfl (.ofRep measRep measRep_mean) μ.flip
    (biadditiveToBilinear p (fun m (c : k) => c • m) (fun _ _ _ => smul_add _ _ _) fun _ _ _ => add_smul _ _ _) te scMul_mean.flip smul_mean₂.flip
    (fun a m f => Subtype.ext (funext fun _ => ZMod.map_smul (measRep a) (f.1 _) m))
    (fun a m c => (congrArg (ω _ • ·) ((measRep a).map_smul c m)).trans (smul_smul _ _ _)) fun _ _ _ _ => trivial
  let i := (Submodule.inclusion (sc_le_cc (𝔟 := 𝔟) (k := k) (J := J))).toAddMonoidHom
  have φ : (plain ccRep σ).Hom (plain (scRep w measRep .univ) σ) (.id _) id i (.id _) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => id⟩
  let q : Heis E 𝔟 k J →* Heis E 𝔟 k J := Heis.diag
  have hq {a} (h : a ∈ q.ker) : a.g = 1 := congrArg Heis.g (show q a = 1 from h)
  have t : (plain ccRep σ).Tot ⊤ I := by
    refine ⟨fun f => ?_, fun s f g => ?_, fun _ _ => trivial, fun a _ s f => ?_⟩ <;> ext ψ c
    · exact (hI _ _ _ c).trans (ht.deg _ (by simp) _ (CompactlySupportedMeasureFamilies.isSch_evaluation f c))
    · simp [hI _ _ _ c, int_add]
    · have e : (s.map ((plain ccRep σ).mv a)).map (Heis.heisenbergToAffineSnd ·.1) = (s.map (Heis.heisenbergToAffineSnd ·.1)).map (Heis.heisenbergToAffineSnd a * ·) := by simp
      have (l : _) : (ccRep a f).1 (line 𝔟 (Heis.heisenbergToAffineSnd a).v 1 + mat 𝔟 (Heis.heisenbergToAffineSnd a).γ.val l) = measRep a (f.1 l) :=
        congrArg (fun l => measRep a (f.1 l)) ((w a).symm_apply_apply l)
      rw [hI _ _ _ c, e, ht.eqv _ _ _ (CompactlySupportedMeasureFamilies.isSch_evaluation _ c)]
      simp only [this, σ, twistedRepresentation_apply, Meas.smul_apply, measRep_apply _ _ c]
      rw [int_mul, hI _ _ _ (by fun_prop)]; rfl
  refine ⟨I, (φ.quasiIso_restriction_of_injective p (A := q.ker) injective_id (Submodule.inclusion_injective sc_le_cc) (fun _ _ => le_rfl) fun _ => ?_).1.sph
    (plain_means (fun a _ => Subtype.ext (funext fun _ => measRep_mean a _)) mσ) (fun _ => rfl) t ?_ ?_, hI⟩
  · obtain ⟨s, ge, rat⟩ := ge
    rw [show CarrierData.reach (@id Unit) i.range = fun _ => i.range from funext fun _ => if_pos (by simp)]
    refine CompactlySupportedMeasureFamilies.ex p ⟨fun _ a _ b => Heis.comm (hq a) (hq b), fun _ _ => rfl⟩ (fun a => -line 𝔟 a.w 1) (fun a h f => funext fun l => ?_) (fun a h m => ?_) ge (fun u m => ?_) fun f => ?_
    · change measRep (q a) (f.1 ((affAct 𝔟 (Heis.heisenbergToAffineSnd a)).symm l)) = _
      simp [show q a = 1 from h, affAct_symm, hq h, sub_eq_add_neg]
    · change σ (q a) m = m
      rw [show q a = 1 from h, map_one]; rfl
    · obtain ⟨v, rfl⟩ := rat u m
      exact ⟨⟨1, 0, -v, 1⟩, rfl, by simp [line_minus]⟩
    · refine ⟨?_, fun h => ⟨⟨f.1, h.const, f.2.2, by simp⟩, rfl⟩⟩
      rintro ⟨f, rfl⟩
      refine te.inductionOn f (fun m f => (isSch (SchwartzSubmodule₂.cast k 1 f)).per.mono fun t h l => ?_) fun _ _ a b => (Filter.Eventually.and a b).mono fun _ h => h.1.add h.2
      exact congrArg (· • m) (smul_left_injective (ZMod p) (one_ne_zero' k) (h l))
  · ext s f ψ c
    rw [cob_apply]
    refine (map_cob (AddMonoidHom.mk' (fun m : Meas _ k => m ψ) fun _ _ => rfl) _ s).trans ?_
    simpa only [AddMonoidHom.mk'_apply, hI _ _ _ c, ArtinSoluble.Z.K.cob_map, Pi.zero_apply, Meas.zero_apply] using ht.closed (s.map (Heis.heisenbergToAffineSnd ·.1)) _ (CompactlySupportedMeasureFamilies.isSch_evaluation f c)
  · suffices ∀ s f, I s (i f) = z s f by convert s₁; funext s f; simpa [pull_apply] using this s f
    refine fun s f => te.inductionOn f (fun m f => ?_) fun _ _ a b => by rw [map_add, t.add, s₁.tot.add, a, b]
    ext ψ c
    rw [ez, hI _ _ _ c, CarrierData.homog_neg, List.map_map, ite_eq_left_iff.2 fun n => (ht.deg _ (by simpa using n) _ (isSch _)).symm]
    refine .trans (congrArg _ (funext fun l => ?_)) (int_mul' (tr _) _ (m ψ))
    exact (ZMod.map_smul (AddMonoidHom.mk' (fun m : Meas _ k => m ψ) fun _ _ => rfl) (f.1 l) m).trans (smul_one_mul _ _).symm

set_option maxHeartbeats 800000 in
theorem IsTr.exists_fourier (D : Kernel p E 𝔞 𝔟 k) : ∃ z, (cube 𝔟 ω).IsSph (Pic.comap Heis.lin L) (Fintype.card J) z ∧
    ∀ s f, massPs (z (List.map (·, none) s) f) = tr (s.map Heis.heisenbergToAffineFst) f.1 := by
  have : MeanClosed p (CompactlySupportedMeasureFamilies (J → 𝔟) k : Set ((J → 𝔟) → Meas (J → 𝔟) k)) := ⟨fun v h =>
    ⟨(closed_of_perfect mean_pow_pi (fam_perfect p E)).mem v fun i => (h i).1, (h 0).2.mono fun _ ne e => ne (mean_eq_zero (p := p) (A := Meas (J → 𝔟) k) 0 e)⟩⟩
  obtain ⟨I, s, hI⟩ := ht.exists_integral tw ge
  have me := cube_means (p := p) (𝔟 := 𝔟) (ω := ω)
  have s := s.pull (Y := ⟨1, heisRep, (cube 𝔟 ω).σ, fun _ => (cube 𝔟 ω).car {none}, fun a _ _ _ => (cube 𝔟 ω).map_mem a (Set.mapsTo_singleton.2 rfl)⟩)
    (q := Heis.diag) (π := id) (a := dirac) (b := ps.toLinearMap.toAddMonoidHom)
    ⟨fun _ _ => rfl, fun a f => Subtype.ext (funext fun l => by
      obtain ⟨l, rfl⟩ := (affAct 𝔟 (Heis.heisenbergToAffineFst a)).surjective l
      change (heisRep a f).1 _ • δ k _ = measRep a (f.1 ((affAct 𝔟 (Heis.heisenbergToAffineFst a)).symm _) • δ k ((affAct 𝔟 (Heis.heisenbergToAffineFst a)).symm _))
      ext ψ c; meas [heisRep_apply, measRep_apply]; ring), fun a m _ => by simp [psRep_apply, measRep_eq, Sym.aut_ps], fun S m _ => by
      simp only [opt]; rw [if_pos (Set.mem_singleton _)]; exact ps_lam m _⟩
    ⟨me.1, me.2, fun _ => me.3 _⟩ (fun v => Subtype.ext (funext fun l => smul_mean₂.left (δ k l) fun i => (v i).1 l)) fun v _ => IsMean.hom ps v
  rw [← Pic.comap_comp] at s
  obtain ⟨z, s, e⟩ := s.extend (π := fun _ => none) (a := .id _) me ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => (cube 𝔟 ω).mono (Set.image_subset_iff.2 fun _ _ => rfl)⟩ .id
    (injective_of_subsingleton _) injective_id (fun _ h => (cube 𝔟 ω).mono (h.image_const _).ge) Heis.sym.ker fun st => by
      refine CarrierData.Central.ex_of_good p ⟨fun _ a _ b => Heis.comm a b, fun a (h : a.g = 1) => ?_⟩ st .top le_top fun S f _ => ?_
      · exact (congrArg (optAct (vecAct.comp Sym.lin)) h).trans (map_one _)
      by_cases h : S ⊆ .range fun _ : Unit => none
      · exact AddSubgroup.mem_sup_left (CarrierData.mem_reach.2 (.inr ⟨h, f, rfl⟩))
      obtain ⟨_ | v, m, ne⟩ := Set.not_subset.1 h
      · simp at ne
      obtain ⟨n, u, g, hg, e⟩ := D.lam_unit (S := Subtype.val '' (some ⁻¹' S)) ⟨v, m, rfl⟩ v.2 (isSch f).per
      refine AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨trivial, n, fun i => ⟨⟨1, u i, 0, 1⟩, rfl⟩, fun i => .mulLeft (g i),
        fun i y m => ⟨opt_ind (fun B : Submodule k _ => y ∈ B → g i * y ∈ B) S (by simp +contextual) ((Lam 𝔟 k _).mul_mem (hg i).2) m,
          fun a (h : a.g = 1) => by simp [psRep_apply, h, mul_left_comm]⟩, fun F _ => ?_⟩)
      have (i : _) : heisRep (⟨1, u i, 0, 1⟩ : Heis E 𝔟 k J)⁻¹ f = f := by
        refine (congrArg _ ?_).trans (heisRep.inv_self_apply _ _)
        ext l; simp [heisRep_apply, affAct_symm, Periodic.sub_eq (hg i).1]
      conv_rhs => rw [← one_mul (F f), ← e, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp [this, psRep_apply, τ]; ring
  refine ⟨z, s, fun s f => ?_⟩
  have := congrArg massPs (e (s.map (·, ())) f)
  rw [List.map_map] at this
  refine this.trans ((massPs_ps _).trans ((hI _ _ _ continuous_const).trans ?_))
  rw [List.map_map, List.map_map]
  exact congrArg (tr _) (funext fun l => (congrArg (f.1 l * ·) (δ_apply continuous_const)).trans (mul_one _))

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
