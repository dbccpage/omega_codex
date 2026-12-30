import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.AdelicCuspForms GeneralLinearForms.Main.Top

abbrev Cls (k : Type) [Field k] [NumberField k] : Type := Ad k ⧸ AdeleRing.principalSubgroup (𝓞 k) k

variable {k : Type} [Field k] [NumberField k]

theorem integral_eq_mass [AdeleTopologyProperties k] {ι : Type} [Fintype ι] {Q : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] {F : Q → ℂ} (hF : Continuous F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) {p : (ι → Ad k) → Q} (hp : Continuous p) {c : ℂ} (h0 : ∀ x, avg (fun y => F (p y + x)) = c) :
    ∫ x, F x ∂μ = μ.real Set.univ • c := by
  have := (adelicAnalysis_average_holds k ι).prob
  have hi : Integrable (Function.uncurry fun y x => F (p y + x)) (((muP k ι).restrict (Set.univ.pi fun _ => D0 k)).prod μ) :=
    .of_bound (hF.comp ((hp.comp continuous_fst).add continuous_snd)).aestronglyMeasurable C (.of_forall fun _ => hC _)
  have e := integral_integral_swap hi
  simp only [integral_add_left_eq_self, integral_const, probReal_univ, one_smul] at e
  rw [e]
  exact (congrArg _ (funext h0)).trans (integral_const _)

theorem compact_cls : CompactSpace (Cls k) := by
  let π := QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 k) k)
  have z (a : k) : π (algebraMap k _ a) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨a, rfl⟩
  obtain ⟨h1, -, ⟨R, hR⟩, -⟩ := adelic_analysis_strong_approximation k
  refine ⟨((adelic_analysis_box_statement k R).image (f := π) QuotientAddGroup.continuous_mk).of_isClosed_subset isClosed_univ fun y _ => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨a, ha, -⟩ := h1 x
  exact ⟨_, hR ha, by rw [map_add, z, zero_add]⟩

theorem continuous_blk {n i : ℕ} : Continuous fun y : Blk n i → Ad k => blk y := continuous_matrix fun a b => by
  simp only [blk, of_apply]; split_ifs <;> fun_prop

theorem integral_blk [AdeleTopologyProperties k] {n i : ℕ} {Φ : (Blk n i → Ad k) → ℂ} (cont : Continuous Φ) {C : ℝ} (hC : ∀ y, ‖Φ y‖ ≤ C) (per : Per Φ)
    [MeasurableSpace (Cls k)] [BorelSpace (Cls k)] (μ : Measure (Fin n → Fin n → Cls k)) [μ.IsAddHaarMeasure] :
    ∫ x, Φ (fun p => Quotient.out (x p.1.1 p.1.2)) ∂μ = μ.real Set.univ • avg Φ := by
  let π := QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 k) k)
  have := compact_cls (k := k)
  let F : (Fin n → Fin n → Cls k) → ℂ := fun x => Φ fun p => Quotient.out (x p.1.1 p.1.2)
  have e (x : Fin n → Fin n → Ad k) : F (fun a b => π (x a b)) = Φ fun p => x p.1.1 p.1.2 := by
    have (y : Ad k) : ∃ a : k, (π y).out = algebraMap k _ a + y :=
      let ⟨⟨_, a, rfl⟩, h⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 k) k) y; ⟨a, h.trans (add_comm ..)⟩
    choose c hc using this
    exact (congrArg Φ (funext fun p => hc _)).trans (per (fun p => c (x p.1.1 p.1.2)) fun p => x p.1.1 p.1.2)
  have hF : Continuous F := by
    have q := IsOpenQuotientMap.piMap fun _ : Fin n => IsOpenQuotientMap.piMap fun _ : Fin n =>
      QuotientAddGroup.isOpenQuotientMap_mk (N := AdeleRing.principalSubgroup (𝓞 k) k)
    exact q.continuous_comp_iff.1 ((cont.comp (f := fun (x : Fin n → Fin n → Ad k) (p : Blk n i) => x p.1.1 p.1.2) (by fun_prop)).congr fun x => (e x).symm)
  refine integral_eq_mass μ hF (fun _ => hC _) (p := fun (y : Blk n i → Ad k) a b => π (blk y a b))
    (continuous_pi fun a => continuous_pi fun b => QuotientAddGroup.continuous_mk.comp (continuous_blk.matrix_elem a b)) fun x => ?_
  refine Eq.trans (congrArg _ (funext fun y => ?_)) ((adelicAnalysis_average_holds k (Blk n i)).shift Φ (fun p : Blk n i => (x p.1.1 p.1.2).out) cont per)
  have e1 : ((fun a b => π (blk y a b)) + x) = fun a b => π (blk y a b + (x a b).out) := by
    funext a b
    exact ((map_add π _ _).trans (congrArg _ (x a b).out_eq)).symm
  have e2 : (fun p : Blk n i => blk y p.1.1 p.1.2 + (x p.1.1 p.1.2).out) = y + fun p : Blk n i => (x p.1.1 p.1.2).out := by
    funext p
    exact congrArg (· + _) (dif_pos p.2)
  exact (congrArg F e1).trans ((e fun a b => blk y a b + (x a b).out).trans (congrArg Φ e2))

theorem integral_const_term [AdeleTopologyProperties k] {n : ℕ} {φ : G k n → ℂ} (cont : Continuous φ) (bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C)
    (inv : ∀ (γ : GL (Fin n) k) g, φ (GeneralLinearGroup.map (algebraMap k (Ad k)) γ * g) = φ g)
    [MeasurableSpace (Cls k)] [BorelSpace (Cls k)] (μ : Measure (Fin n → Fin n → Cls k)) [μ.IsAddHaarMeasure] (i : ℕ) (g : G k n) :
    ∫ x, φ (uni (fun p : Blk n i => Quotient.out (x p.1.1 p.1.2)) * g) ∂μ = μ.real Set.univ • avg fun y : Blk n i → Ad k => φ (uni y * g) := by
  obtain ⟨C, hC⟩ := bdd
  have cuni : Continuous fun y : Blk n i → Ad k => uni y :=
    Units.continuous_iff.2 ⟨continuous_const.add continuous_blk, continuous_const.sub continuous_blk⟩
  have c : Continuous fun y : Blk n i → Ad k => φ (uni y * g) := cont.comp' (cuni.mul continuous_const)
  have per : Per fun y : Blk n i → Ad k => φ (uni y * g) := fun ξ y => by
    show φ (uni (ra ξ + y) * g) = φ (uni y * g)
    rw [uni_add, mul_assoc]
    exact (congrArg (fun u => φ (u * (uni y * g))) (uni_rat ξ)).trans (inv (uni ξ) (uni y * g))
  exact integral_blk c (fun _ => hC _) per μ

end GeneralLinearForms.LanglandsGroupStatements
