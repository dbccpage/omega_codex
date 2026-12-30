import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasureDefs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.PartialNorms.Padic
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.OrdinaryPlaces
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
noncomputable section
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open Matrix NumberField Filter Topology ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt psi schwartz coset gauss herm Induces)
open scoped Nat
open ArtinSoluble.Z.K.Katz (pe padicEmb_eq_padicEmbHom padicEmbHom_algebraMap)
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData E p)

theorem nonempty_Φ : Nonempty X.Φ := by
  obtain ⟨σ⟩ : Nonempty (E →+* ℂ) := inferInstance
  by_cases h : σ ∈ X.Φ
  exacts [⟨σ, h⟩, ⟨_, (X.type σ).2 h⟩]

def sg : E →+* ℂ := (nonempty_Φ X).some
theorem auxElement_mem : sg X ∈ X.Φ := (nonempty_Φ X).some.2

def om : ℂ_[p] := X.Ω ⟨_, auxElement_mem X⟩
def pr : Pl E := (existsUnique_induces X.ι (sg X)).exists.choose

theorem induces_prime : Induces X.ι (sg X) (pr X) := (existsUnique_induces X.ι (sg X)).exists.choose_spec
theorem proj_mem₂ : pr X ∈ X.conn := ⟨_, auxElement_mem X, induces_prime X⟩
theorem p_mem : (p : 𝓞 E) ∈ (pr X).asIdeal := (exists_induces X.ι _).1 ⟨_, induces_prime X⟩
theorem not_isReal_sg : ¬ ComplexEmbedding.IsReal (sg X) := fun h =>
  (X.type _).1 (by rw [ComplexEmbedding.isReal_iff.1 h]; exact auxElement_mem X) (auxElement_mem X)

theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

theorem norm_pe_le_iff_val_le (x y : Af E) : ‖pe X (sg X) x‖ ≤ ‖pe X (sg X) y‖ ↔ val (pr X) x ≤ val (pr X) y := by
  obtain ⟨e, -, -, h, k⟩ := padicEmb_spec (induces_prime X)
  rw [← padicEmb_eq_padicEmbHom, k, k, h]; rfl

theorem mk_zpow {a : E} (h : a ≠ 0) (w : Pl E) : ∃ n : ℤ, FinitePlace.mk w a = (w.asIdeal.absNorm : ℝ) ^ n :=
  ArtinSoluble.X.Katz.PadicPartialNorm.norm_eq ((map_ne_zero (algebraMap E (w.adicCompletion E))).2 h)

variable {X} (rank : Module.finrank ℚ E = 2)
include rank

theorem Φ_eq : X.Φ = {sg X} :=
  (Finset.eq_of_subset_of_card_le (by simp [auxElement_mem]) (by simp [X.card_Φ, rank])).symm

theorem conn_eq : X.conn = {pr X} := Set.eq_singleton_iff_unique_mem.2 ⟨proj_mem₂ X, fun w ⟨σ, m, i⟩ => by
  rw [Φ_eq rank, Finset.mem_singleton] at m
  exact (existsUnique_induces X.ι σ).unique i (m ▸ induces_prime X)⟩

variable (split : X.mixed = ∅)
include split

theorem eps_spec {a : E} (h : a ≠ 0) : X.ι (FinitePlace.mk (pr X) a * sg X a) ∈ Witt p ∧ ‖X.ι (FinitePlace.mk (pr X) a * sg X a)‖ = 1 := by
  have ab (σ w) (i : Induces X.ι σ w) : w ∈ ⋃ σ, {w | Induces X.ι σ w} ∧ (σ ∈ X.Φ ↔ w ∈ X.conn) :=
    ⟨Set.mem_iUnion.2 ⟨σ, i⟩, fun m => ⟨σ, m, i⟩, fun m => by_contra fun n => split.subset ⟨m, σ, n, i⟩⟩
  have fin : (⋃ σ : E →+* ℂ, {w | Induces X.ι σ w}).Finite :=
    Set.finite_iUnion fun σ => Set.Subsingleton.finite fun _ a _ b => (existsUnique_induces X.ι σ).unique a b
  have sub : X.conn ⊆ ⋃ σ, {w | Induces X.ι σ w} := fun w ⟨σ, _, i⟩ => (ab σ w i).1
  let z : (Af E)ˣ := Units.map (algebraMap E (Af E)).toMonoidHom (.mk0 a h)
  have := And.intro (ArtinSoluble.X.Katz.PadicPartialNorm.mem_witt ab fin sub z) (ArtinSoluble.X.Katz.PadicPartialNorm.norm_eq_one ab fin sub z)
  rw [conn_eq rank, Φ_eq rank, finprod_mem_singleton, Finset.prod_singleton, padicEmb_eq_padicEmbHom] at this
  rw [_root_.map_mul, ← padicEmbHom_algebraMap]; exact this

theorem absNorm_prime₂ : (pr X).asIdeal.absNorm = p := by
  refine ((Nat.dvd_prime hp.1).1 ?_).resolve_left (mt Ideal.absNorm_eq_one_iff.1 (pr X).isPrime.ne_top)
  simpa [Φ_eq rank] using ArtinSoluble.Z.K.Katz.absNorm_conn split (p_mem X) fun w le =>
    IsDedekindDomain.HeightOneSpectrum.ext ((pr X).isMaximal.eq_of_le w.isPrime.ne_top le) ▸ proj_mem₂ X

theorem finitePlace_mk_prime (a : E) : FinitePlace.mk (pr X) a = ‖X.ι (sg X a)‖ := by
  obtain rfl | h := eq_or_ne a 0
  · simp only [_root_.map_zero, norm_zero]
  obtain ⟨n, e⟩ := mk_zpow h (pr X)
  have := (eps_spec rank split h).2
  rw [e, absNorm_prime₂ rank split] at this ⊢
  exact eq_of_inv_mul_eq_one (by simpa [norm_p] using this)

theorem exists_quad (b : X.b = 1) : ∃ χ, IsQuad X χ := by
  refine ⟨⟨⟨fun a => ⟨_, (eps_spec rank split a.ne_zero).1⟩, Subtype.ext (by simp)⟩, fun a b => Subtype.ext ?_⟩, rank, split, b, fun σ m a => ?_⟩
  · simp only [Units.val_mul, _root_.map_mul, Complex.ofReal_mul, Subring.coe_mul]; ring
  rw [Φ_eq rank, Finset.mem_singleton] at m
  obtain ⟨n, e⟩ := mk_zpow a.ne_zero (pr X)
  refine ⟨n, show X.ι _ = _ from ?_⟩
  rw [e, absNorm_prime₂ rank split, m]; simp [mul_comm]

omit rank split in
theorem eps_eq {χ} (q : IsQuad X χ) (a : Eˣ) : (χ a : ℂ_[p]) = X.ι (FinitePlace.mk (pr X) a * sg X a) := by
  obtain ⟨n, e⟩ := q.eps _ (auxElement_mem X) a
  have one : ‖(χ a : ℂ_[p])‖ = 1 := (ArtinSoluble.Z.K.Witt.norm_le _).antisymm <| by
    have := norm_mul_le_of_le (le_refl ‖(χ a : ℂ_[p])‖) (ArtinSoluble.Z.K.Witt.norm_le (χ a⁻¹))
    rw [← Subring.coe_mul, ← _root_.map_mul] at this
    simpa using this
  rw [e, norm_mul, norm_zpow, norm_p, _root_.inv_zpow] at one
  rw [e, finitePlace_mk_prime q.rank q.split, eq_of_mul_inv_eq_one one]; simp [mul_comm]

end ArtinAllFields.Kron.KroneckerKatzMeasure
