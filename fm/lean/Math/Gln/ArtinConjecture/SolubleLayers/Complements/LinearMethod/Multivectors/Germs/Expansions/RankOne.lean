import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.UniformOverconvergence.ConvergenceDomain
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.OneForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
import Gln.ArtinConjecture.SolubleLayers.Complements.ZetaCocycles.InducedUnramified
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Multivectors.UniformOverconvergence
open Filter Topology
open Fam hiding Generic decompositionEmbedding₂
open Ultra (HasLim)
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

variable {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {S S₀ : Set (Place p)} [Fact (IsLevel L.toSubgroup S)]
  {π : ℕ → Z.Form} {C : Coef p} {ν : Ch L}

theorem coeff_ne {π : Z.Form} (h : IsBasic B W π) {v} (u : π.Unr v) : (π.euler (π.pl v)).coeff π.N ≠ 0 := by
  have le := ArtinSoluble.Z.Ind.le_natDegree (B := B.toZ) h.le_E u
  rw [le.antisymm (Partner.locWell.2.1 π _)]
  exact Polynomial.leadingCoeff_ne_zero.2 (Polynomial.ne_zero_of_natDegree_gt (π.odd.pos.trans_le le))

theorem toral_one {π : Z.Form} (h : IsBasic B W π) {v e} (u : π.Unr v) (t : ToralAt π v e) : ToralAt π v 1 := by
  refine t.imp fun V k => ⟨k.1, k.2.1, k.2.2.1, fun w d => Matrix.ext_iff_mulVec.2 fun x => ?_⟩
  have := (Z.Form.CentralCharacterDeterminant.unr_of_coeff k.1 (coeff_ne h u)).ge (Submodule.mem_top (x := x))
  open Z Z.Form FC in simpa using (mem_inertiaInvariants_ker_monodromy₂.1 this).1 w d

theorem unram_cen (h : IsLim B W L π S₀ C) (unr : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → (π m).Unr v) (v : B.PrimesAboveP L) :
    Unram (B.comp v.emb (cen B L π)) := fun u n => by
  obtain ⟨e, he⟩ := exists_embSeq L B
  obtain ⟨ω, l, cc⟩ := h.cen_spec
  rw [← eventually_const (f := (NatHyperfilter : Filter ℕ)) (p := _ = _)]
  filter_upwards [cc, Par.eventually_comp he l h.isFix_cen.fin v, he.eventually_decompositionEmbedding_mem_iff h.field, l.alg _ h.field, h.basic, unr] with m cc k hK al ba unr
  obtain ⟨w, a, b⟩ := (Par.resDeg_eq_and_deg_artinMap_eq_neg_ord (hK v)).2 u
  refine Units.ext ((k (art _ u)).symm.trans ?_)
  rw [← a, Z.Form.CentralCharacterDeterminant.of_full (B := B.toZ) al cc.2 _ w, b, Par.ord_eq_iff.2 (n.trans (zpow_zero _).symm), neg_neg, zpow_zero, Units.val_one]
  rw [Z.Form.H, Polynomial.coeff_map, map_ne_zero, Par.place_eq]
  exact coeff_ne ba (unr _ (B.toZ.char_inducedPlace _))

variable (L S) in
theorem exists_expands (𝔰 : Source B) (hW : 0 < W.κ) (s) : ∃ c m P, 0 < c ∧ (edge B L S).Far P ∧ ∀ (st : ℕ → Stage B (1 : Ch L) S) S₀ π C, Fam.Approx W st S₀ →
    IsLim B W L π S₀ C → (∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → (π m).Unr v) → ∃ bs, Expands (C := C) (𝔰.values W) s c m P st π bs := by
  obtain ⟨J, A, _, c, a, P, null, far, h⟩ := 𝔰.one_core hW s (.one (L := L)) S one_pos
    (fun v => ⟨((normHom (α := v.K)).toMonoidHom.comp (Units.coeHom _)).ker, Subgroup.isOpen_of_mem_nhds _ (LocalCharacterWeights.eventually_norm p v.K)⟩) ⊥ fun _ => one_mem _
  obtain ⟨c, m, c0, U, near, pair⟩ := pairing null
  refine ⟨c, m, _, c0, far.and (far_of_near near), fun st S₀ π C ap hπ unr => ?_⟩
  obtain ⟨e, tor⟩ := hπ.toral
  obtain ⟨S', hS⟩ := hπ.field.exists_setSeq hπ.level.1
  have rat : ∀ᶠ m in NatHyperfilter, ∀ v ∉ S' m, (π m).Unr v ∧ ∀ i, ((π m).H B.ι v).coeff i ∈ C.IntegersInComplexPadic :=
    Z.los_eventually_forall fun v h => (hπ.unr v ((hS.not_mem v).2 h)).and (hπ.rat v ((hS.not_mem v).2 h))
  suffices k : ∀ᶠ j in NatHyperfilter, ∃ b : ∀ k : ℕ, ↥(I₀ C.Br (edge B L S) ^ k), ∀ n δ, P n δ → ∀ (z : Roots p ℂ_[p]), ∀ χ ∈ U, (edge B L S).θ z n * δ = χ →
      (st j).Adm W s χ → HasSum (term (edge B L S) c m χ C.Br.subtype fun k => b k) ((st j).target (𝔰.values W) s (π j) n χ) by
    obtain ⟨b, k⟩ := k.choice
    exact ⟨fun j k => b j k, fun j k => (b j k).2, k.mono fun j k n δ h z χ e => k n δ h.1 z χ (e ▸ h.2 z) e⟩
  filter_upwards [ap.field.unique hπ.field, hπ.basic, ap.cen _ _ _ hπ, tor, isLev_seq hπ.level ap.field hS, (hS.not_mem _).1 (ap.q_out true), rat, unr]
    with i hG ba cen tor lev hq rat un
  obtain ⟨I, _, j, g, x, h⟩ := h C bot_le (st i) (π i) (S' i) _ hG ba (fun v => by rw [cen]; exact unram_cen hπ unr v)
    (fun v k => toral_one ba (un v k) (tor v)) tor lev hq rat
  obtain ⟨b, mem, val⟩ := pair C bot_le I j g x
  exact ⟨fun k => ⟨_, mem k⟩, fun n δ hP z χ u e adm => by rw [← h n δ hP z χ e adm]; exact val χ u⟩

end ArtinSoluble.L.Multivectors.UniformOverconvergence
