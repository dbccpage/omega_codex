import Gln.GaussianModel.Cohomology.Lifting.GenericExactness
import Gln.GaussianModel.Cohomology.Lifting.SpecialFibre
import Gln.GaussianModel.Cohomology.Lifting.Formal.Main

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Variety Function Filter ClassSpace GaussianFoundations GaussianFoundations.Laurent
open scoped PowerSeries
variable {k K σ ι κ R R' R'' F : Type} [Field k] [Field K] [Algebra k K] [Unique σ] {t : σ → K} [OpField R] [Algebra k R] [OpField R'] [Algebra k R']
  [OpField R''] [Algebra k R''] [OpField F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] [Fintype ι] [Fintype κ]

structure Expansion (k R F : Type) [Field k] [OpField R] [Algebra k R] [OpField F] [Algebra k F] [Algebra K F] (t : σ → K) where
  alg : R⟦X⟧ →ₐ[k] F
  var : alg .X = algebraMap K F (t default)
  copy (e : Site ↪ Site) (p : R⟦X⟧) : alg (p.mapAlgHom (copyAlg k R e)) = copyAlg K F e (alg p)

def Expansion.comap (θ : Expansion k R' F t) (φ : R →ₒ[k] R') : Expansion k R F t :=
  ⟨θ.alg.comp (PowerSeries.mapAlgHom φ.alg), (congrArg θ.alg (PowerSeries.map_X _)).trans θ.var, fun e p =>
    .trans (congrArg θ.alg (PowerSeries.ext fun _ => apply_copyAlong φ.toOpHom ..)) (θ.copy e _)⟩

theorem Expansion.comap_comap (θ : Expansion k R'' F t) (ψ : R' →ₒ[k] R'') (φ : R →ₒ[k] R') : (θ.comap ψ).comap φ = θ.comap (ψ.comp φ) := rfl

namespace Family
variable (𝒱 : Family k t) {𝒳 : Family k t} (θ : Expansion k R F t)

structure Fibres (z : ClassSpace 𝒱.Y F × ClassSpace 𝒱.P R) : Prop where
  pres : ∃ (ι : Type) (_ : Fintype ι) (p : Pres 𝒱.X R⟦X⟧ ι), (p.map (𝒱.toGeneric θ.alg)).Has z.1 ∧ (p.map (𝒱.toSpecial R)).Has z.2
  chi (a : 𝒱.X.G) : chi (twist (𝒱.j.deg a) z.1) = chi (twist (X := 𝒱.P) a z.2)

def formal : Submodule ℝ (ClassSpace 𝒱.Y F × ClassSpace 𝒱.P R) := .span ℝ {z | 𝒱.Fibres θ z}

variable {𝒱 θ} {e : ClassSpace 𝒱.Y F} {e₀ : ClassSpace 𝒱.P R}

theorem chi_formal (h : (e, e₀) ∈ 𝒱.formal θ) : chi e = chi e₀ :=
  Submodule.span_induction (p := fun z _ => chi z.1 = chi z.2) (fun _ h => by simpa using h.chi 0) (by simp) (by simp +contextual) (by simp +contextual) h

theorem formal_induction {θ' : Expansion k R' F t} (u : ClassSpace 𝒱.Y F →L[ℝ] ClassSpace 𝒱.Y F) (v : ClassSpace 𝒱.P R →L[ℝ] ClassSpace 𝒱.P R')
    (H : ∀ z, 𝒱.Fibres θ z → 𝒱.Fibres θ' (u z.1, v z.2)) (h : (e, e₀) ∈ 𝒱.formal θ) : (u e, v e₀) ∈ 𝒱.formal θ' :=
  Submodule.span_le (p := (𝒱.formal θ').comap (u.toLinearMap.prodMap v.toLinearMap)).2 (fun z h => Submodule.subset_span (H z h)) h

theorem map_formal {θ : Expansion k R' F t} {φ : R →ₒ[k] R'} : (e, e₀) ∈ 𝒱.formal (θ.comap φ) → (e, ClassSpace.map φ.alg e₀) ∈ 𝒱.formal θ :=
  formal_induction (.id ..) _ fun z ⟨⟨ι, _, p, a, b⟩, c⟩ => ⟨⟨ι, _, p.along (PowerSeries.mapAlgHom φ.alg), by rwa [Pres.map_map], by
    have := b.along φ.alg; simp only [Pres.along, Pres.map_map] at this ⊢; exact this⟩, fun g => by rw [← map_twist, chi_map]; exact c g⟩

theorem twist_formal (g : 𝒱.X.G) : (e, e₀) ∈ 𝒱.formal θ → (twist (𝒱.j.deg g) e, twist (X := 𝒱.P) g e₀) ∈ 𝒱.formal θ :=
  formal_induction _ _ fun z ⟨⟨ι, _, p, a, b⟩, c⟩ => ⟨⟨ι, _, { p with deg := p.deg + g }, by
    convert a.twist (𝒱.j.deg g) using 1; exact Pres.ext (map_add 𝒱.j.deg p.deg g) rfl, b.twist g⟩, fun d => by simpa using c (d + g)⟩

theorem eventually_fibres : ∀ᶠ d in atTop, ∀ E : 𝒱.X.Rep R, E.Syzygy d → 𝒱.Fibres θ (ClassSpace.generic 𝒱.j (θ.alg.comp (constant k R)) E.cl, pull 𝒱.fromSpecial E.cl) := by
  filter_upwards [eventually_syzygy 𝒱.fromSpecial 0, eventually_syzygy 𝒱.j.toExtend 0] with d sp gen E s
  obtain ⟨n, p, l, -⟩ := exists_pres s.isSheaf
  replace s := l.symm.syzygy s
  refine ⟨⟨_, inferInstance, p.along (constant k R), ?_, ?_⟩, fun _ => 𝒱.chi_fibres ..⟩ <;> rw [← l.cl, Pres.map_map]
  · obtain ⟨G, u, c⟩ := p.rep.exists_change ((𝒱.X.ground_extend K).changes_alg (θ.alg.comp (constant k R)))
    have a := (gen F G (c.syzygy s)).1
    have := ((p.presents.change (θ := ⟨𝒱.X.extendMap K, _, fun c => ⟨_, Map.Linear.commutes c, ((θ.alg.comp (constant k R)).commutes c).trans (IsScalarTower.algebraMap_apply k K F c)⟩⟩) c).pull 𝒱.j.toExtend).has ((c.isSheaf s.isSheaf).pull _ a)
    rw [Pres.map_map, ← pull_cl _ (c.isSheaf s.isSheaf) a, ← c.cl s.isSheaf] at this
    convert this using 2
    exacts [Arrow.ext (show 𝒱.j = (𝒱.X.extendMap K).comp 𝒱.j.toExtend by simp) rfl, rfl]
  · rw [pull_cl _ s.isSheaf (sp R _ s).1]
    convert (p.presents.pull 𝒱.fromSpecial).has (s.isSheaf.pull _ (sp R _ s).1) using 2
    exact Arrow.ext rfl (RingHom.ext PowerSeries.constantCoeff_C)

def Lifts (θ : Expansion k R' F t) (φ : R →ₒ[k] R') (p : 𝒱.Hom 𝒳) (q : ClassSpace 𝒳.Y F) (ν : ClassSpace 𝒳.P R → ℝ) : Prop :=
  ∃ D : Operator 𝒳.P R R', D.Acts φ ν ∧ ∀ {e e₀}, (e, e₀) ∈ 𝒱.formal (θ.comap φ) → (act p.gen q e, D p.special e₀) ∈ 𝒱.formal θ

variable [𝒳.Y.IsSmooth] {θ : Expansion k R' F t} {φ : R →ₒ[k] R'} {p : 𝒱.Hom 𝒳}

theorem Lifts.combine {q q' ν ν'} (h : Lifts θ φ p q ν) (h' : Lifts θ φ p q' ν') (a b : ℝ) : Lifts θ φ p (a • q + b • q') (a • ν + b • ν') :=
  let ⟨_, d, e⟩ := h; let ⟨_, d', e'⟩ := h'
  ⟨_, d.combine d' a b, fun m => by simpa using add_mem (Submodule.smul_mem _ a (e m)) (Submodule.smul_mem _ b (e' m))⟩

theorem Hom.deg_comm (p : 𝒱.Hom 𝒳) (a) : p.gen.deg (𝒳.j.deg a) = 𝒱.j.deg (p.total.deg a) := congr(($p.comm).deg a).symm

theorem lifts_lines (ℓ : 𝒳.X.G →₀ ℝ) :
    Lifts θ φ p (ℓ.linearCombination ℝ fun a => twist (𝒳.j.deg a) 1) fun x => ℓ.linearCombination ℝ fun a => chi (twist (X := 𝒳.P) a x) := by
  have (a : 𝒳.X.G) : Lifts θ φ p (twist (𝒳.j.deg a) 1) _ :=
    ⟨_, acts_twist (P := 𝒳.P) φ a, fun m => by rw [twist_cap, one_act, p.deg_comm]; exact twist_formal _ (map_formal m)⟩
  induction ℓ using Finsupp.induction with
  | zero => convert (this 0).combine (this 0) 0 0 <;> simp
  | single_add a c ℓ _ _ h => convert (this a).combine h c 1 <;> simp

variable (θ φ p) in
theorem eventually_times : ∀ᶠ d in atTop, ∀ {n} (m : Pres 𝒳.X R'⟦X⟧ (Fin n)) {ν z}, (m.map (𝒳.toGeneric θ.alg)).rep.Syzygy d → Represents φ (m.map (𝒳.toSpecial R')).rep ν →
    𝒱.Fibres (θ.comap φ) z → ∃ (ι : Type) (_ : Fintype ι) (q : Pres 𝒱.X R'⟦X⟧ ι), (q.map (𝒱.toGeneric θ.alg)).Has (act p.gen (m.map (𝒳.toGeneric θ.alg)).rep.cl z.1) ∧
      (q.map (𝒱.toSpecial R')).Has ((m.map (𝒳.toSpecial R')).operator φ p.special z.2) := by
  filter_upwards [eventually_has_act p.gen] with d H n m ν z s r ⟨⟨ι, _, q, a, b⟩, _⟩
  refine ⟨_, inferInstance, (m.map (.of p.total (PowerSeries.mapAlgHom (Pairing.sites k R').left))).box
    (q.along (PowerSeries.mapAlgHom ((Pairing.sites k R').right.comp φ.alg))), ?_, ?_⟩
  · convert H s a using 1
    simp only [Pres.times, Pres.along, Pres.map_map, Pres.map_box]
    congr 2
    exacts [Arrow.ext p.comm (RingHom.ext (θ.copy _)), Arrow.ext rfl (RingHom.ext fun x => θ.copy _ (x.mapAlgHom φ.alg))]
  · have := r.has p.special b
    simp only [Pres.times, Pres.along, Pres.map_map, Pres.map_box] at this ⊢; exact this

variable (𝒳) in
theorem exists_lifts : ∃ C : ℝ, ∀ {R : Type} [OpField R] [Algebra k R] {μ : ClassSpace 𝒳.P R →L[ℝ] ℝ} {c}, 0 < c → IsTest μ c → ∃ E : Ext k R,
    ∀ {F : Type} [OpField F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] (θ : Expansion k E F t),
      ∃ q, ‖q‖ ≤ c * C ∧ ∀ {𝒱 : Family k t} (p : 𝒱.Hom 𝒳), Lifts θ E.emb p q μ := by
  obtain ⟨n, g, ℓ, H⟩ := exists_formal 𝒳.flat
  obtain ⟨C, bound⟩ := exists_norm_le_of_frees 𝒳.Y n (𝒳.j.deg <| g ·)
  choose B line using fun a => exists_norm_line_le 𝒳.Y (𝒳.j.deg a)
  refine ⟨C + ℓ.sum fun a c => ‖c‖ * B a, @fun R _ _ μ c pos test => ?_⟩
  obtain ⟨E, M, ν, first, next, rep⟩ := H R (c⁻¹ • μ) fun Λ j σ e x => by simpa [abs_of_pos pos, inv_mul_le_iff₀ pos] using test Λ j σ e x
  refine ⟨E, @fun F _ _ _ _ θ => ?_⟩
  let G (j) := ((M.pres j).map (𝒳.toGeneric θ.alg)).rep
  have short : ∀ j, (G (j + 1)).Short _ (G j) := 𝒳.short M θ.var (fun j => (rep j).self) fun j a => by
    rw [(rep j).chi_self, (rep _).chi_self, next, ← chi_map E.emb.alg, map_twist, map_twist]; simp [add_comm]
  have sheaf := Rep.isSheaf_of_resolution short fun _ => isSheaf_frees ..
  have sum (j) : (G j).cl + (G (j + 1)).cl = (n j : ℝ) • twist (𝒳.j.deg (g j)) 1 := by rw [add_comm, ← (short j).cl (sheaf _) (sheaf _), cl_frees, Fintype.card_fin]
  have syz (j) : (G j).Syzygy j := j.rec (sheaf 0) fun j h => ⟨_, _, short j, isFree_frees .., h⟩
  refine ⟨c • ((G 0).cl - ℓ.linearCombination ℝ fun a => twist (𝒳.j.deg a) 1), ?_, @fun 𝒱 p => ?_⟩
  · rw [norm_smul_of_nonneg pos.le]; gcongr
    exact norm_sub_le_of_le (bound F G short) (norm_sum_le_of_le _ fun a _ => by simp only [LinearMap.smulRight_apply, LinearMap.id_apply, norm_smul]; grw [line])
  suffices h : Lifts θ E.emb p (G 0).cl (ν 0) by
    convert h.combine (lifts_lines ℓ) c (-c) using 1
    exacts [by module, by ext; simp [first, Finsupp.linearCombination_apply, mul_add, pos.ne']; exact (add_neg_cancel_comm ..).symm]
  obtain ⟨d, big⟩ := eventually_atTop.1 (eventually_times θ E.emb p)
  refine Nat.decreasingInduction (motive := fun j _ => Lifts θ E.emb p (G j).cl (ν j)) (fun j _ h => ?_) ⟨_, (rep d).acts, formal_induction _ _ fun z h => ?_⟩ d.zero_le
  · convert h.combine (lifts_lines (.single (g j) (n j))) (-1) 1 using 1
    exacts [by simp [← sum], by ext; simp [← next]]
  have pres (j) (l : d ≤ j) := big j l (M.pres j) (syz j) (rep j) h
  have le (a j) (l : d ≤ j) : ∀ᶠ m : ℕ in atTop,
      chi (twist (𝒱.j.deg (a + m • 𝒱.X.pol)) (act p.gen (G j).cl z.1)) ≤ ν j (push p.special (twist (X := 𝒱.P) (a + m • 𝒱.X.pol) z.2)) := by
    obtain ⟨_, _, q, x, y⟩ := pres j l
    simpa only [x.cl, y.cl, (rep j).chi_operator] using 𝒱.eventually_chi_le θ.var y.sheaf x.sheaf a
  refine ⟨pres d le_rfl, fun a => eq_of_ray (X := 𝒱.P) chi chi (g := 𝒱.X.pol) (h := 𝒱.j.deg 𝒱.X.pol) ?_⟩
  filter_upwards [le a d le_rfl, le a (d + 1) d.le_succ] with m u v
  rw [twist_twist, twist_twist, ← map_nsmul, ← map_add, add_comm _ a, (rep d).chi_operator]
  generalize a + m • 𝒱.X.pol = b at *
  have x := congr(chi (twist (𝒱.j.deg b) (act p.gen $(sum d) z.1)))
  have y := next d (push p.special (twist (X := 𝒱.P) b z.2))
  rw [← push_twist, chi_push, twist_twist, add_comm _ b] at y
  have w := h.chi (b + p.total.deg (g d))
  simp only [map_add, map_smul, add_apply, smul_apply, twist_cap, one_act, p.deg_comm, twist_twist, smul_eq_mul] at x w
  linarith [x.trans ((congrArg _ w).trans y.symm)]

end Family
end GaussianCohomology.Lift
