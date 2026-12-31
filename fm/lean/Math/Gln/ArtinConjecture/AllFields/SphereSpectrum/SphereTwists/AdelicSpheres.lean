import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.VectorGroupSphere
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.AdelicLine.Line
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
open Matrix
open ArtinSoluble.Z.K (Af Pl idem)

theorem Frame.tw_congr {p : ℕ} [Fact p.Prime] [StableData p] [Stable p] {G : Type} [Group G]
  {Q H : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [T2Space Q] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {r : Representation ℤ H Q} (D : Frame p r) (f f' : G →* H) (e : ∀ g, r (f g) = r (f' g)) : Pic.comap f D.tw = Pic.comap f' D.tw := by
  let α := D.act.comap (Aff.along r f)
  have k (f' : G →* H) (e : ∀ g, r (f g) = r (f' g)) := D.model (Aff.map f' (.id Q) fun g => LinearMap.congr_fun (e g)) (Aff.lin (r.comp f)) f' (fun _ => rfl)
    α.mn.bar (.aff _ _ _ D.div denseRange_id) .id bijective_id .id (by simp [α, ← e])
  obtain ⟨⟨c, c1, c2⟩, b, b1, b2⟩ := k f fun _ => rfl, k f' e
  exact c1.unique Aff.lin_surj c2 b1 ((nz_iff b2.1 (b1.1.1.res _ Subtype.val_injective)).2 ((b2.surj 1 trivial).imp fun _ => .imp_right ne_zero_of_eq_one))

variable (p : ℕ) [Fact p.Prime] {E : Type} (J : Type) [Field E] [NumberField E] [Fintype J] [DecidableEq J] (T : Set (Pl E))

theorem mem_half {T : Set (Pl E)} {a} : a ∈ PerfectRings.half T ↔ idem T * a = a := .rfl

def adMat (A : Matrix J J (Af E)) : (J → PerfectRings.half T) →+ J → PerfectRings.half T :=
  .mk' (fun x i => ⟨(A *ᵥ fun j => (x j).1) i, sum_mem fun j _ => (mul_left_comm _ _ _).trans (congrArg _ (x j).2)⟩)
    fun _ _ => funext fun i => Subtype.ext (congrFun (mulVec_add A _ _) i)

def adRep : Representation ℤ (GL J (Af E)) (J → PerfectRings.half T) :=
  ⟨⟨fun a => (adMat J T a).toIntLinearMap, LinearMap.ext fun _ => funext fun i => Subtype.ext (congrFun (one_mulVec _) i)⟩,
    fun a b => LinearMap.ext fun _ => funext fun i => Subtype.ext (congrFun (mulVec_mulVec _ a.1 b.1).symm i)⟩

theorem adRep_apply (a x i) : (adRep J T a x i).1 = ∑ j, a.1 i j * (x j).1 := rfl

theorem adRep_rat (γ : GL J E) (x) : adRep J T (γ.map (algebraMap E (Af E))) x = PerfectRings.mat _ γ.1 x := by
  ext1 i; ext1; simp [adRep_apply, PerfectRings.mat_apply, PerfectRings.form_apply, Algebra.smul_def]

theorem dense_line : DenseRange fun v : J → E => PerfectRings.line (PerfectRings.half T) v 1 := DenseRange.piMap fun _ => PerfectRings.AdelicHalfLine.dense T

theorem half_compl {T : Set (Pl E)} (x : PerfectRings.half T) : idem Tᶜ * x.1 = 0 := by
  linear_combination x.1 * ArtinAllFields.Cx.idem_add_compl T - mem_half.1 x.2

theorem adRep_part (a) : adRep J T (ArtinAllFields.Cx.part T a) = adRep J T a := LinearMap.ext fun x => funext fun i => Subtype.ext <| Finset.sum_congr rfl fun j _ => by
  show (idem T * a.1 i j + idem Tᶜ * (1 : Matrix J J (Af E)) i j) * (x j).1 = a.1 i j * (x j).1
  linear_combination a.1 i j * mem_half.1 (x j).2 + (1 : Matrix J J (Af E)) i j * half_compl (x j)

variable [NumberField.IsTotallyComplex E]

open ArtinAllFields.Cx in
theorem exists_adFrame : ∃ D : Frame p (adRep J T), D.g = Fintype.card J * ∑ᶠ v ∈ T, locDeg p v := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Submodule (Af E) (J → Af E), ∀ x : J → Af E, x ∈ Q ↔ ∀ j, idem T * x j = x j :=
    ⟨⟨⟨⟨{x | ∀ j, x j ∈ PerfectRings.half T}, fun a b j => add_mem (a j) (b j)⟩, fun _ => zero_mem _⟩,
      fun c x m j => (mul_left_comm _ c (x j)).trans (congrArg (c * ·) (m j))⟩, fun _ => .rfl⟩
  obtain ⟨e, ad, -, ori⟩ := exists_adic (p := p) (g := Fintype.card J * ∑ᶠ v ∈ T, locDeg p v) (fun _ => T) Q hQ (by simp) inferInstance
  let u : (J → PerfectRings.half T) ≃ₜ+ Q := ⟨⟨⟨fun x => ⟨fun j => x j, (hQ _).2 fun j => (x j).2⟩, fun x j => ⟨_, (hQ _).1 x.2 j⟩, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩,
    .subtype_mk (by fun_prop) _, continuous_pi fun j => ((continuous_apply j).comp continuous_subtype_val).subtype_mk _⟩
  have := ad.compact; have := ad.countable
  refine exists_frame (e := e.comp u.toAddMonoidHom) ⟨⟨PerfectRings.Tate.small⟩, inferInstance, u.toHomeomorph.isOpenEmbedding.locallyCompactSpace,
    u.toHomeomorph.secondCountableTopology, u.symm.toHomeomorph.isHomeomorph.comp (ad.homeo.comp u.toHomeomorph.isHomeomorph),
    ad.quot.comp u.toHomeomorph.isOpenQuotientMap, fun L x => ad.tame (L.comap u.symm.toAddMonoidHom u.symm.continuous) (u x)⟩
    (continuous_pi fun i => .subtype_mk (continuous_finset_sum _ fun j _ => ((Units.continuous_val.comp continuous_fst).matrix_elem i j).mul (by fun_prop)) _)
    ((Units.coeHom _).comp ((eps p .univ ℤ_[p]).comp (GeneralLinearGroup.det⁻¹.comp (part T))))
    (Units.continuous_val.comp ((EpsilonCharacter.continuous_eps _).comp (GeneralLinearGroup.continuous_det.comp (Lc.continuous_part T)).inv)) fun a => ?_
  let h := u.toAddMonoidHom.comp ((adRep J T a).toAddMonoidHom.comp u.symm.toAddMonoidHom)
  obtain ⟨A, L, a1, a2, a3⟩ := ori (part T a) h (fun x => (hQ _).2 fun j => by
      rw [show (part T a).1 = idem T • a.1 + idem Tᶜ • 1 from rfl, eq_sub_of_add_eq' (idem_add_compl T)]
      simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ((a.1 *ᵥ x) j - x j) * Kron.idem_mul_self T) fun x => by dsimp only [h]; rw [← adRep_part]; rfl
  refine ⟨A, L.map u.symm.toAddMonoidHom, fun x => a1 (u x), ⟨a2.1.image u.symm.continuous, u.symm.toHomeomorph.isOpenMap _ a2.2, by simp⟩, ?_⟩
  have : (L.map u.symm.toAddMonoidHom).map (adRep J T a).toAddMonoidHom = (L.map h).map u.symm.toAddMonoidHom := by simp only [AddSubgroup.map_map]; rfl
  rwa [this, AddSubgroup.relIndex_map_map_of_injective _ _ u.symm.injective, AddSubgroup.relIndex_map_map_of_injective _ _ u.symm.injective]

def adFrame : Frame p (adRep J T) := (exists_adFrame p J T).choose

def ratTw [StableData p] [Stable p] : Pic p (GL J E) := Pic.comap (GeneralLinearGroup.map (algebraMap E (Af E))) (adFrame p J T).tw

variable [StableData p] [Stable p]

theorem comap_part : Pic.comap (ArtinAllFields.Cx.part T) (adFrame p J T).tw = (adFrame p J T).tw :=
  ((adFrame p J T).tw_congr _ (.id _) (adRep_part J T)).trans (Pic.comap_id _)

theorem ratTw_mul_compl : ratTw p J T * ratTw p J Tᶜ = ratTw p J .univ := by
  have z (y : PerfectRings.half Tᶜ) : idem T * y.1 = 0 := by simpa using half_compl y
  refine (Frame.tw_add (adFrame p J (.univ : Set (Pl E))) (adFrame p J T) (adFrame p J Tᶜ) _ _ _
    ⟨⟨⟨fun x j => ⟨x.1 j + x.2 j, ?_⟩, fun x => (fun j => PerfectRings.FayIdentity.hl T (x j), fun j => PerfectRings.FayIdentity.hl Tᶜ (x j)), fun x => ?_, fun x => ?_⟩,
    fun _ _ => funext fun _ => Subtype.ext (add_add_add_comm _ _ _ _)⟩, ?_, ?_⟩ fun γ x y => ?_).symm
  · rw [mem_half, show idem (.univ : Set (Pl E)) = 1 by simpa using ArtinAllFields.Cx.idem_add_compl (K := E) ∅, one_mul]
  · refine Prod.ext ?_ ?_ <;> exact funext fun j => Subtype.ext ((mul_add _ _ _).trans (by simp [z, half_compl, ← mem_half]))
  · exact funext fun j => Subtype.ext ((add_mul _ _ _).symm.trans (by rw [ArtinAllFields.Cx.idem_add_compl, one_mul]))
  · exact continuous_pi fun _ => .subtype_mk (by fun_prop) _
  · refine .prodMk ?_ ?_ <;> exact continuous_pi fun j => (PerfectRings.AdelicHalfLine.continuous_halfLine _).comp (by fun_prop)
  exact funext fun i => Subtype.ext (congrFun (mulVec_add _ _ _) i).symm

variable {J} in
theorem ratTw_block {G J' : Type} [Group G] [Fintype J'] [DecidableEq J'] (B : G →* GL (J ⊕ J') E) (f : G →* GL J E) (h : ∀ g, (B g).1 = fromBlocks (f g).1 0 0 1) :
    Pic.comap B (ratTw p _ T) = Pic.comap f (ratTw p J T) := by
  simp only [ratTw, ← Pic.comap_comp]
  refine (Frame.tw_add _ (adFrame p J T) (adFrame p J' T) _ (.comp (GeneralLinearGroup.map (algebraMap E _)) f) 1
    (.mk' Homeomorph.sumArrowHomeomorphProdArrow.symm fun _ _ => funext (by rintro (_ | _) <;> rfl)) fun γ x y => ?_).trans (by rw [comap_one, mul_one])
  show Sum.elim _ _ = adRep _ _ _ (Sum.elim x y)
  ext1 (i | i) <;> simp [adRep_rat, h, PerfectRings.mat_apply, PerfectRings.form_apply, Matrix.one_apply]

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
