import Gln.GaussianModel.Ramanujan.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.UnipotentFundamentalDomain

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.Main.SatakeParameterComparison
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.AdelicCuspForms RamanujanBound.Statement

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem integral_eq_zero [AdeleTopologyProperties k] {ι : Type} [Fintype ι] (av : AdelicAverageProperties k ι) {Q : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] {F : Q → ℂ} (hF : Continuous F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) {p : (ι → Ad k) → Q} (hp : Continuous p) (h0 : ∀ x, avg (fun y => F (p y + x)) = 0) : ∫ x, F x ∂μ = 0 := by
  have := av.prob
  have hi : Integrable (Function.uncurry fun y x => F (p y + x)) (((muP k ι).restrict (Set.univ.pi fun _ => D0 k)).prod μ) :=
    .of_bound (hF.comp ((hp.comp continuous_fst).add continuous_snd)).aestronglyMeasurable C (.of_forall fun _ => hC _)
  have e := integral_integral_swap hi
  simp only [integral_add_left_eq_self, integral_const, probReal_univ, one_smul] at e
  rw [e]
  exact (congrArg _ (funext h0)).trans (integral_zero _ _)

theorem unipotent_eq {R : Type} [CommRing R] (i : ℕ) (x : Fin n → Fin n → R) : unipotent i x = uni fun p : Blk n i => x p.1.1 p.1.2 := by
  refine Units.ext (congrArg (1 + ·) ?_)
  ext a b
  simp [blk]

theorem isCuspForm (adl : AdelesLocallyCompact) (bx : St_box) (sa : St_sa) (av : St_avg) (cu : St_cusp) {φ : G k n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) : RamanujanBound.Statement.IsCuspForm φ := by
  have := adl k
  refine ⟨h.ne, h.cont, h.bdd, h.inv, ?_⟩
  intro _ _ μ _ i hi hin g
  obtain ⟨C, hC⟩ := h.bdd
  let π := QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 k) k)
  have z (a : k) : π (algebraMap k _ a) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨a, rfl⟩
  have : CompactSpace (AdeleClass k) := by
    obtain ⟨h1, -, ⟨R, hR⟩, -⟩ := sa k
    refine ⟨((bx k R).image (f := π) QuotientAddGroup.continuous_mk).of_isClosed_subset isClosed_univ fun y _ => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    obtain ⟨a, ha, -⟩ := h1 x
    exact ⟨_, hR ha, by rw [map_add, z, zero_add]⟩
  let F : (Fin n → Fin n → AdeleClass k) → ℂ := fun x => φ (unipotent i (fun a b => (x a b).out) * g)
  have e (x : Fin n → Fin n → Ad k) : F (fun a b => π (x a b)) = φ (uni (fun p : Blk n i => x p.1.1 p.1.2) * g) := by
    have (y : Ad k) : ∃ a : k, (π y).out = algebraMap k _ a + y :=
      let ⟨⟨_, a, rfl⟩, h⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 k) k) y; ⟨a, h.trans (add_comm ..)⟩
    choose c hc using this
    rw [← h.inv (uni fun p : Blk n i => c (x p.1.1 p.1.2)), ← mul_assoc]
    refine congrArg (fun u => φ (u * g)) ?_
    rw [unipotent_eq]
    refine Eq.trans ?_ ((uni_add _ _).trans (congrArg (· * _) (uni_rat _)))
    exact congrArg _ (funext fun p => hc _)
  have cb : Continuous fun y : Blk n i → Ad k => blk y := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  have cuni : Continuous fun y : Blk n i → Ad k => uni y := Units.continuous_iff.2 ⟨continuous_const.add cb, continuous_const.sub cb⟩
  have hF : Continuous F := by
    have q := IsOpenQuotientMap.piMap fun _ : Fin n => IsOpenQuotientMap.piMap fun _ : Fin n =>
      QuotientAddGroup.isOpenQuotientMap_mk (N := AdeleRing.principalSubgroup (𝓞 k) k)
    refine q.continuous_comp_iff.1 ((h.cont.comp ((cuni.comp (f := fun (x : Fin n → Fin n → Ad k) (p : Blk n i) => x p.1.1 p.1.2) (by fun_prop)).mul continuous_const)).congr fun x => (e x).symm)
  refine integral_eq_zero (av k (Blk n i)) μ hF (fun _ => hC _) (p := fun y a b => π (blk y a b))
    (continuous_pi fun a => continuous_pi fun b => QuotientAddGroup.continuous_mk.comp (cb.matrix_elem a b)) fun x => ?_
  refine Eq.trans (congrArg _ (funext fun y => ?_)) (((cu k n φ).1 h).2 i hi hin (uni (fun p : Blk n i => (x p.1.1 p.1.2).out) * g))
  rw [← mul_assoc, ← uni_add]
  refine Eq.trans (congrArg F ?_) ((e fun a b => blk y a b + (x a b).out).trans (congrArg (fun u => φ (uni u * g)) ?_))
  · funext a b
    exact ((map_add π _ _).trans (congrArg _ (x a b).out_eq)).symm
  · funext p
    exact congrArg (· + _) (dif_pos p.2)

theorem hasSatake {v : Pl k} {φ : G k n → ℂ} {α : Fin n → ℂ} (h : Sat v φ (Finset.univ.val.map α)) : HasSatake v φ α := by
  refine ⟨h.2.1, fun ϖ hϖ j _ hj g => ?_⟩
  have e : (heckeMatrix ϖ j : GL (Fin n) _) = blockScalarDiagonal j ϖ := by
    refine Units.ext (congrArg diagonal (funext fun a => ?_))
    exact apply_ite Units.val _ _ _
  rw [e, ← Finset.esymm_map_val]
  exact h.2.2 ϖ hϖ j hj g

theorem unramified (adl : AdelesLocallyCompact) (bx : St_box) (sa : St_sa) (av : St_avg) (cu : St_cusp) (H : ∀ n, Ramanujan n) (f : Form k) (v : Pl k) (a : Multiset ℂ)
    (h : Sat v f.φ a) : ∀ z ∈ a, ‖z‖ = 1 := by
  obtain ⟨α, rfl⟩ : ∃ α : Fin f.n → ℂ, a = Finset.univ.val.map α := by
    obtain ⟨l, rfl⟩ := Quot.exists_rep a
    have hl : l.length = f.n := h.1
    refine ⟨fun i => l.get (i.cast hl.symm), ?_⟩
    rw [Fin.univ_val_map, ← List.ofFn_congr hl, List.ofFn_get]
    rfl
  intro z hz
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
  exact H _ k v f.φ α (isCuspForm adl bx sa av cu f.cusp) (hasSatake h) i

end GeneralLinearForms.Main.SatakeParameterComparison
