import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.SchwartzDefs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.BumpFunctions
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis.Sv
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} {K : ℝ} {j : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {F : RamanujanSelberg.G k r → ℂ}

namespace TestFunctionChange
open A12.P3.SmoothApproximation

theorem cont_cpt (v : RamanujanSelberg.Pl k) : Continuous fun g : RamanujanSelberg.G k r => cpt v g :=
  Continuous.units_map _ (continuous_id.matrix_map ((RestrictedProduct.continuous_eval v).comp continuous_snd))

theorem continuous_projection_places (T : Finset (RamanujanSelberg.Pl k)) : Continuous fun g : RamanujanSelberg.G k r => prT T g := continuous_pi fun v => cont_cpt v.1

theorem cont_jFin (v : RamanujanSelberg.Pl k) : Continuous fun x : GL (Fin r) (v.adicCompletion k) => RamanujanSelberg.finitePlaceEmbedding v x := by
  have this (ι : v.adicCompletion k →ₙ+* RamanujanSelberg.Ad k) (c : Continuous ι) : Continuous (RamanujanSelberg.emb (n := r) ι) :=
    Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map c))
  let f (x : v.adicCompletion k) : RestrictedProduct (fun u : RamanujanSelberg.Pl k => u.adicCompletion k) (fun u => u.adicCompletionIntegers k) (𝓟 {v}ᶜ) :=
    ⟨Pi.single v x, fun u (n : u ≠ v) => by simp [n]⟩
  have c : Continuous f := RestrictedProduct.continuous_rng_of_principal.2 (continuous_single (A := fun u : RamanujanSelberg.Pl k => u.adicCompletion k) v)
  exact this _ (continuous_const.prodMk ((RestrictedProduct.continuous_inclusion (le_principal_iff.2 (Set.finite_singleton v).compl_mem_cofinite)).comp c))

theorem component_complexPlaceEmbed (v : RamanujanSelberg.Pl k) (w : InfinitePlace k) (x : GL (Fin r) ℂ) : cpt v (complexPlaceInclusion₂ w x) = 1 :=
  .trans (Units.ext (Matrix.ext fun _ _ => by exact add_zero _)) (map_one (cpt v))

theorem nat_le {v : RamanujanSelberg.Pl k} (n : ℕ) (z : v.adicCompletion k) : Valued.v (n * z) ≤ Valued.v z :=
  (map_mul ..).trans_le (mul_le_of_le_one_left' (natCast_mem (v.adicCompletionIntegers k) n))

theorem exists_replace_components (Y : ∀ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k)) {T : Finset (RamanujanSelberg.Pl k)} (off : ∀ w ∈ T, ∀ y g, F (g * RamanujanSelberg.finitePlaceEmbedding w y) = F g) :
    ∃ ρ : RamanujanSelberg.G k r → RamanujanSelberg.G k r, Continuous ρ ∧ (∀ a, Bump.inf (ρ a) = Bump.inf a) ∧ (∀ a, F (ρ a) = F a) ∧
      ∀ a v, cpt v (ρ a) = if v ∈ T then Y v else cpt v a := by
  induction T using Finset.induction with
  | empty => exact ⟨id, continuous_id, by simp⟩
  | insert w T n ih =>
    rw [Finset.forall_mem_insert] at off
    obtain ⟨ρ, c, i, f, e⟩ := ih off.2
    refine ⟨fun a => ρ a * RamanujanSelberg.finitePlaceEmbedding w ((cpt w a)⁻¹ * Y w), c.mul ((cont_jFin w).comp ((cont_cpt w).inv.mul continuous_const)),
      fun a => by rw [Bump.inf.map_mul, Bump.inf_jFin, mul_one, i], fun a => (off.1 ..).trans (f a), fun a v => ?_⟩
    obtain rfl | ne := eq_or_ne v w
    · simp [e, n, Bump.cpt_jFin]
    · simp [e, ne, Bump.cpt_jFin_ne]

theorem uniform {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {h : G → ℂ} (l : IsLocallyConstant h) (c : HasCompactSupport h) :
    ∀ᶠ u in 𝓝 1, ∀ x, h (x * u) = h x := by
  have : ∀ᶠ u in 𝓝 1, ∀ x ∈ tsupport h, h (x * u) = h x := c.isCompact.eventually_forall_of_forall_eventually fun x _ => by
    filter_upwards [(l.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, x),
      (l.comp_continuous continuous_snd).eventually_eq ((1 : G), x)] with z a b using a.trans ((congrArg h (mul_one x)).trans b.symm)
  filter_upwards [this, inv_mem_nhds_one _ this] with u a b x
  by_contra n
  refine n ((image_eq_zero_of_notMem_tsupport fun m => n ?_).trans (image_eq_zero_of_notMem_tsupport (mt (a x) n)).symm)
  simpa using (b _ m).symm

theorem denom {T : Finset (RamanujanSelberg.Pl k)} {C : Set (GT T r)} (c : IsCompact C) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : T) i j, ∀ x ∈ C, Valued.v (n.factorial * (x w).1 i j) ≤ 1 :=
  eventually_all.2 fun w => eventually_all.2 fun i => eventually_all.2 fun j => (Bump.tendsto_factorial w.1).eventually <|
    c.eventually_forall_of_forall_eventually (P := fun z x => Valued.v (z * (x w).1 i j) ≤ 1) fun x _ =>
      ((Valued.isOpen_valuationSubring (w.1.adicCompletion k)).preimage (f := fun z : _ × GT T r => z.1 * (z.2 w).1 i j)
        (continuous_fst.mul ((Units.continuous_val.comp ((continuous_apply w).comp continuous_snd)).matrix_elem i j))).mem_nhds (by simp)

set_option maxHeartbeats 1000000 in
theorem put (hF : IsSchwartzSlice K j Sg F) {T : Finset (RamanujanSelberg.Pl k)} (hT : T ⊆ Sg) {Y : ∀ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k)} {ρ : RamanujanSelberg.G k r → RamanujanSelberg.G k r}
    (c : Continuous ρ) (i : ∀ a, Bump.inf (ρ a) = Bump.inf a) (e : ∀ a v, cpt v (ρ a) = if v ∈ T then Y v else cpt v a)
    {h : GT T r → ℂ} (l : IsLocallyConstant h) (s : HasCompactSupport h) : IsSchwartzSlice K j Sg fun a => h (prT T a) * F (ρ a) := by
  have mul {u : RamanujanSelberg.G k r} (o : ∀ v ∈ T, cpt v u = 1) (a) : ρ (a * u) = ρ a * u ∧ prT T (a * u) = prT T a :=
    ⟨Bump.ext (by simp [i]) fun v => by by_cases m : v ∈ T <;> simp [e, m, o], funext fun v => by simp [prT, o]⟩
  have arch w x := mul fun v _ => component_complexPlaceEmbed v w x
  have D d : der d (fun a => h (prT T a) * F (ρ a)) = fun a => h (prT T a) * der d F (ρ a) := by
    induction d with
    | nil => rfl
    | cons b d ih =>
      have (f : RamanujanSelberg.G k r → ℂ) : der (b :: d) f = fun a => deriv (fun s : ℝ => der d f (a * complexPlaceInclusion₂ b.1 (Matrix.isUnit_exp ((s : ℂ) • b.X)).unit)) 0 := rfl
      simp only [this, ih, arch, deriv_const_mul_field']
  refine ⟨fun d le => ?_, ?_, ?_, ?_, fun v n x m a => ?_, fun v n a z => by simpa only [e, if_neg (mt (@hT v) n)] using hF.unit v n _ (right_ne_zero_of_mul z)⟩
  · simp only [D, arch]
    exact ⟨(l.continuous.comp (continuous_projection_places T)).mul ((hF.sm d le).1.comp c), fun lt a x => ((hF.sm d le).2 lt a _).const_mul _⟩
  · obtain ⟨C, hC⟩ := hF.dec
    obtain ⟨B, hB⟩ := l.continuous.bounded_above_of_compact_support s
    refine ⟨B * C, fun d le a => ?_⟩
    have ci {a b : RamanujanSelberg.G k r} (h : Bump.inf a = Bump.inf b) (w) : cI w a = cI w b := congrArg (fun g : GL _ (InfiniteAdeleRing k) => g.1.map fun z => Bump.toC w (z w)) h
    rw [D, norm_mul, mul_assoc, show SliceArchWeight K a = SliceArchWeight K (ρ a) by simp only [SliceArchWeight, ci (i a), @ci (ρ a)⁻¹ a⁻¹ (by simp [i])]]
    exact mul_le_mul (hB _) (hC d le _) (norm_nonneg _) ((norm_nonneg _).trans (hB 1))
  · obtain ⟨R, R0, hR⟩ := hF.supp
    obtain ⟨n, p, q⟩ := ((denom s.isCompact).and (denom s.isCompact.inv)).exists
    refine ⟨R * n.factorial, by positivity, fun a z w i j => ?_⟩
    simp only [Nat.cast_mul, mul_assoc, map_inv]
    by_cases m : w ∈ T
    · have := subset_tsupport h (left_ne_zero_of_mul z)
      have := And.intro (p ⟨w, m⟩ i j _ this) (q ⟨w, m⟩ i j _ (Set.inv_mem_inv.2 this))
      simp only [Pi.inv_apply, prT] at this
      exact this.imp (nat_le R _).trans (nat_le R _).trans
    · have := hR _ (right_ne_zero_of_mul z) w i j
      simp only [map_inv, e, if_neg m] at this
      rw [mul_left_comm (R : w.adicCompletion k), mul_left_comm (R : w.adicCompletion k)]
      exact this.imp (nat_le ..).trans (nat_le ..).trans
  · obtain ⟨L, L0, hL⟩ := hF.lev
    obtain ⟨M, M0, ε, ε0, hM⟩ := Bump.exists_small T (((continuous_projection_places T).tendsto' 1 1 (funext fun v => map_one (cpt v.1))).eventually (uniform l s))
    refine ⟨L * M, by positivity, fun u a b g => ?_⟩
    have one : Bump.inf u = 1 := Units.ext (Matrix.ext a)
    have p := hM u ⟨fun v => (b v).1, fun v _ i j => ((b v).2 i j).trans (by rw [Nat.cast_mul]; exact nat_le ..)⟩ (by
      rw [show Bump.pr u = Bump.pr 1 by ext w i j : 4 <;> simp only [Bump.pr, Bump.ar_apply_eq_toC, Bump.inf.map_inv, Bump.inf.map_one, one]]
      exact @Metric.mem_ball_self _ (_) _ _ ε0) (prT T g)
    have q := hL (Bump.cut (↑T)ᶜ u) (by simpa only [← Bump.inf_apply, Bump.inf_cut] using a) (fun v => by
      rw [Bump.cpt_cut]; split_ifs
      · exact (b v).imp_right fun h i j => (h i j).trans (by rw [mul_comm, Nat.cast_mul]; exact nat_le ..)
      · simp) (ρ g)
    exact congrArg₂ (· * ·) ((congrArg h (funext fun v => by simp [prT])).trans p)
      ((congrArg F (Bump.ext (by simp [i]) fun v => by by_cases m : v ∈ T <;> simp [e, m])).trans q)
  · simp only [mul fun w h => Bump.cpt_jFin_ne (ne_of_mem_of_not_mem (hT h) n) x, hF.sph v n x m]

end TestFunctionChange

theorem IsSchwartzSlice.swap {T : Finset (RamanujanSelberg.Pl k)} (hT : T ⊆ Sg) {h₀ : RamanujanSelberg.G k r → ℂ}
    (off : ∀ w ∈ T, ∀ y g, h₀ (g * RamanujanSelberg.finitePlaceEmbedding w y) = h₀ g) {H : GT T r → ℂ} {y : GT T r} (hy : H y ≠ 0)
    (hF : IsSchwartzSlice K j Sg fun a => h₀ a * H (prT T a)) :
    Measurable h₀ ∧ ∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h →
      IsSchwartzSlice K j Sg fun a => h₀ a * h (prT T a) := by
  obtain ⟨ρ, c, i, f, e⟩ := TestFunctionChange.exists_replace_components (fun v => if m : v ∈ T then y ⟨v, m⟩ else 1) off
  have p a : prT T (ρ a) = y := funext fun v => by simp [prT, e]
  refine ⟨?_, fun h l s => ?_⟩
  · have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
    simpa [der, f, p, hy] using (((hF.sm [] j.zero_le).1.comp c).div_const (H y)).measurable
  · convert TestFunctionChange.put hF hT c i e (l.comp (· / H y)) (s.comp_left (g := (· / H y)) (zero_div _)) using 2
    simp only [f, p, Function.comp]; field_simp
end ArtinSoluble.X.L7
