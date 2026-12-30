import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.MapToDeRham
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies.AnnulusCohomology
open Filter Topology
open PadicHodge (Qp Γ Ainf σA)
open ArtinGalois.AinfAnnulus (AnnulusBaseChange ιQ sA annulusBaseChangeAction PolynomialVariableImage twistedMatrixAction tensorAnnulusAction toTensorAnnulus)
open scoped Matrix Polynomial
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {d : ℕ} {R O S : Type} [CommRing R] [CommRing O] [CommRing S]

theorem IsAdicallyContinuous₂.map {I : Ideal R} {y : Γ p → R} (h : IsAdicallyContinuous I H y) (x : R →+* O) : IsAdicallyContinuous (I.map x) H fun g => x (y g) := fun k g m =>
  (h k g m).mono fun _ e => by rw [← map_sub, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ e

theorem comp_mulVec (x : R →+* O) (M : Matrix (Fin d) (Fin d) R) (v) : x ∘ (M *ᵥ v) = M.map x *ᵥ x ∘ v := funext (x.map_mulVec M v)

theorem map_smul_matrix₂ (x : R →+* O) (a : R) (M : Matrix (Fin d) (Fin d) R) : (a • M).map x = x a • M.map x := Matrix.ext fun _ _ => x.map_mul _ _

variable {τ : Γ p → Matrix (Fin d) (Fin d) R} {θ : Γ p → R} {c y : Γ p → Fin d → R} {t : R}

variable (H t τ θ) in
def twistedCocycles₃ : Submodule R (Γ p → Fin d → R) where
  carrier := {c | IsCoc (.span {t}) H (fun g => θ g • τ g) c}
  zero_mem' := ⟨by simp, by simp [IsAdicallyContinuous]⟩
  add_mem' a b := ⟨fun g m h n => by simp only [Pi.add_apply, a.mul g m h n, b.mul g m h n, Matrix.mulVec_add]; abel,
    fun i k g m => ((a.cts i k g m).and (b.cts i k g m)).mono fun _ e => by simp only [Pi.add_apply, add_sub_add_comm]; exact add_mem e.1 e.2⟩
  smul_mem' r _ a := ⟨fun g m h n => by simp only [Pi.smul_apply, a.mul g m h n, Matrix.mulVec_smul, smul_add],
    fun i k g m => (a.cts i k g m).mono fun _ e => by simp only [Pi.smul_apply, ← smul_sub]; exact Ideal.mul_mem_left _ _ e⟩

def up (x : R →+* O) : (Γ p → Fin d → R) →ₛₗ[x] Γ p → Fin d → O := ⟨⟨fun c g => x ∘ c g, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩

theorem up_apply (x : R →+* O) (g) : up x c g = x ∘ c g := rfl

theorem up_mem_cocycles (x : R →+* O) (h : c ∈ twistedCocycles₃ H τ θ t) : up x c ∈ twistedCocycles₃ H (fun g => (τ g).map x) (fun g => x (θ g)) (x t) :=
  ⟨fun a m b n => by simp only [up_apply, h.mul a m b n, map_comp_add, comp_mulVec, map_smul_matrix₂], fun i => by
    rw [← Set.image_singleton, ← Ideal.map_span]; exact IsAdicallyContinuous₂.map (h.cts i) x⟩

theorem congr_mod_pow_iff {k} {u v : Fin d → R} : ArtinGalois.AinfAnnulus.ModX t k u v ↔ ∀ i, u i - v i ∈ Ideal.span {t} ^ k := by
  simp [-Ideal.smul_top_eq_map, ArtinGalois.AinfAnnulus.ModX, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
    Ideal.mem_span_singleton', Classical.skolem, funext_iff, mul_comm]

theorem isCocycle_iff_mem_twistedCocycles {ρ : Γ p → (Fin d → R) → Fin d → R} (e : ∀ g ∈ H, ∀ h, ρ g (c h) = θ g • τ g *ᵥ c h) : ArtinGalois.AinfAnnulus.IsCoc t H ρ c ↔ c ∈ twistedCocycles₃ H τ θ t := by
  simp +contextual only [ArtinGalois.AinfAnnulus.IsCoc, congr_mod_pow_iff, eventually_all, e, ← Matrix.smul_mulVec]
  exact ⟨fun h => ⟨h.2, fun i k g m => h.1 k g m i⟩, fun h => ⟨fun k g m i => h.2 i k g m, h.1⟩⟩

def bounds (e : R →+* S) (σ : Γ p → S →+* S) (inv : ∀ g ∈ H, ∀ a, σ g (e a) = e a) (τ : Γ p → Matrix (Fin d) (Fin d) S) (θ : Γ p → S) : Submodule R (Γ p → Fin d → R) where
  carrier := {c | ∃ w : Fin d → S, ∀ g ∈ H, up e c g = θ g • τ g *ᵥ σ g ∘ w - w}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨v, a⟩ ⟨w, b⟩ => ⟨v + w, fun g m => by simp only [map_add, Pi.add_apply, a g m, b g m, map_comp_add, Matrix.mulVec_add]; module⟩
  smul_mem' r _ := fun ⟨w, a⟩ => ⟨e r • w, fun g m => by
    rw [map_smulₛₗ, Pi.smul_apply, a g m, show σ g ∘ (e r • w) = e r • σ g ∘ w by ext; simp [inv g m], Matrix.mulVec_smul]; module⟩

theorem up_eval (e : R →+* S) (s : S) (G : R[X]) (g) :
    up (Polynomial.eval₂RingHom e s) (G • up Polynomial.C c - up Polynomial.C y) g = G.eval₂ e s • e ∘ c g - e ∘ y g := by
  ext; simp [up_apply, Polynomial.eval₂_sub]

theorem map_rel (x : R →+* O) {a b : R} {u v w z : Fin d → R} {M : Matrix (Fin d) (Fin d) R} (h : a • u - v = b • M *ᵥ z - w) :
    x a • x ∘ u - x ∘ v = x b • M.map x *ᵥ x ∘ z - x ∘ w := funext fun i => by simpa [x.map_mulVec] using congrArg x (congrFun h i)

variable [Algebra ℤ_[p][X] R] [Algebra ℤ_[p][X] O]

variable (p R) in
def sH : Ainf p →+* AnnulusBaseChange p R := (algebraMap (ArtinGalois.AinfAnnulus.AnnulusTensor p R) _).comp (Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap _ (ArtinGalois.AinfAnnulus.Q p)))

theorem sH_apply (a) : sH p R a = sA p R a := rfl

theorem ιQ_eq (a) : ιQ p R a = algebraMap (ArtinGalois.AinfAnnulus.AnnulusTensor p R) _ (ArtinGalois.AinfAnnulus.iR p R a) := PadicHodge.compMap_of ..

theorem sH_algebraMap_padicInt (a : ℤ_[p]) : sH p R (algebraMap _ _ a) = ιQ p R (algebraMap ℤ_[p][X] R (.C a)) := by
  rw [ιQ_eq, ArtinGalois.AinfAnnulus.baseChangeInclusion_apply_eq_tmul_one, Algebra.TensorProduct.tmul_one_eq_one_tmul, ArtinGalois.AinfAnnulus.algebraMap_annulus_eq_aeval, Polynomial.aeval_C]; rfl

theorem act_ιQ (g a) : annulusBaseChangeAction p R g (ιQ p R a) = ιQ p R a := by
  rw [ιQ_eq, annulusBaseChangeAction, PadicHodge.compMap_of]; exact congrArg _ ((ArtinGalois.AinfAnnulus.annulusTensorAction p R g).commutes a)

theorem act_sH (g a) : annulusBaseChangeAction p R g (sH p R a) = sH p R (σA g a) := (PadicHodge.compMap_of ..).trans <|
  congrArg (fun q : ArtinGalois.AinfAnnulus.Q p => algebraMap (ArtinGalois.AinfAnnulus.AnnulusTensor p R) (AnnulusBaseChange p R) (1 ⊗ₜ q)) ((ArtinGalois.AinfAnnulus.annulusGaloisAction_mk p g (.C a)).trans (congrArg _ (ArtinGalois.AinfAnnulus.actPre_C p g a)))

open ArtinGalois.AinfAnnulus in
theorem exists_map (x : R →ₐ[ℤ_[p][X]] O) : ∃ F : AnnulusBaseChange p R →+* AnnulusBaseChange p O, (∀ a, F (ιQ p R a) = ιQ p O (x a)) ∧ (∀ a, F (sH p R a) = sH p O a) ∧
    ∀ g a, F (annulusBaseChangeAction p R g a) = annulusBaseChangeAction p O g (F a) := by
  obtain ⟨F, h⟩ : ∃ F : AnnulusTensor p R →+* AnnulusTensor p O, ∀ a q, F (a ⊗ₜ q) = x a ⊗ₜ q := ⟨(Algebra.TensorProduct.map x (.id _ _)).toRingHom, fun _ _ => rfl⟩
  have e (a) : F (iR p R a) = iR p O (x a) := by rw [baseChangeInclusion_apply_eq_tmul_one, baseChangeInclusion_apply_eq_tmul_one, h]
  have le : Ideal.span {AnnulusTensorVariable p R} ≤ (Ideal.span {AnnulusTensorVariable p O}).comap F := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span ((e _).trans (congrArg _ (x.commutes _))))
  refine ⟨PadicHodge.compMap _ _ F le, fun a => by rw [ιQ_eq, ιQ_eq, PadicHodge.compMap_of, e],
    fun a => (PadicHodge.compMap_of _ _ F le (1 ⊗ₜ algebraMap _ _ a)).trans (by rw [h, map_one x]; rfl), fun g a => ?_⟩
  have l := (span_le_comap p R g).trans (Ideal.comap_mono le)
  rw [annulusBaseChangeAction, annulusBaseChangeAction, PadicHodge.compMap_comp _ _ _ _ _ (F.comp (annulusTensorAction p R g).toRingHom) _ _ l fun _ => rfl,
    PadicHodge.compMap_comp _ _ _ _ _ (F.comp (annulusTensorAction p R g).toRingHom) _ _ l fun z => ?_]
  induction z using TensorProduct.induction_on with
  | zero => simp only [RingHom.map_zero]
  | tmul a q => rw [h]; exact (h a (annulusActionPolynomial p g q)).symm
  | add _ _ a b => simp only [RingHom.map_add, a, b]

variable (H) in
abbrev Inv : Type := {a : Ainf p // ∀ g ∈ H, σA g a = a}

variable (T : Inv H) {G : R[X]}

theorem act_eval (g) (m : g ∈ H) (G : R[X]) : annulusBaseChangeAction p R g (G.eval₂ (ιQ p R) (sH p R T)) = G.eval₂ (ιQ p R) (sH p R T) := by
  rw [Polynomial.hom_eval₂, act_sH, T.2 g m, show (annulusBaseChangeAction p R g).comp (ιQ p R) = _ from RingHom.ext (act_ιQ g)]

variable (τ θ) in
irreducible_def bd : Submodule R[X] (Γ p → Fin d → R[X]) :=
  bounds (Polynomial.eval₂RingHom (ιQ p R) (sH p R T)) (annulusBaseChangeAction p R) (act_eval T) (fun g => (τ g).map (ιQ p R)) fun g => ιQ p R (θ g)

variable (τ θ) in
def cl : (Γ p → Fin d → R) →ₗ[R] _ ⧸ bd τ θ T := (bd τ θ T).mkQ.restrictScalars R ∘ₗ ((Algebra.linearMap R R[X]).compLeft _).compLeft _

theorem cl_eq : G • cl τ θ T c = cl τ θ T y ↔
    ∃ w, ∀ g ∈ H, G.eval₂ (ιQ p R) (sH p R T) • toTensorAnnulus p R (c g) - toTensorAnnulus p R (y g) = tensorAnnulusAction p R τ θ g w - w := by
  refine (Submodule.Quotient.eq (bd τ θ T) (x := G • up Polynomial.C c) (y := up Polynomial.C y)).trans ?_
  rw [bd_def]
  exact exists_congr fun w => forall₂_congr fun g _ => (up_eval ..).congr_left

theorem cl_zero : G • cl τ θ T c = 0 ↔ ∃ w, ∀ g ∈ H, G.eval₂ (ιQ p R) (sH p R T) • toTensorAnnulus p R (c g) = tensorAnnulusAction p R τ θ g w - w := by
  rw [← (cl τ θ T).map_zero, cl_eq]
  simp only [Pi.zero_apply, show toTensorAnnulus p R (0 : Fin d → R) = 0 from funext fun _ => RingHom.map_zero _, sub_zero]

theorem cl_map (x : R →+* O) (hx : ∀ a, x (algebraMap ℤ_[p][X] _ a) = algebraMap _ _ a) (h : G • cl τ θ T c = cl τ θ T y) :
    G.map x • cl (fun g => (τ g).map x) (fun g => x (θ g)) T (up x c) = cl _ _ T (up x y) := by
  obtain ⟨F, (a : ∀ a, _ = ιQ p O (x a)), b, e⟩ := exists_map ⟨x, hx⟩
  obtain ⟨w, h⟩ := (cl_eq T).1 h
  refine (cl_eq T).2 ⟨F ∘ w, fun g m => ?_⟩
  have := map_rel F (h g m)
  rw [Polynomial.hom_eval₂, b, show F.comp (ιQ p R) = (ιQ p O).comp x from RingHom.ext a, ← Polynomial.eval₂_map, Matrix.map_map] at this
  simp only [Function.comp_def, toTensorAnnulus, a, e] at this
  exact this

variable (H τ θ) in
structure Small (U : Set (Γ p)) (b : ℕ) (t : R) : Prop where
  dvd : t ^ b ∣ p
  mat : IsMat (.span {t}) H τ
  triv : ∀ g ∈ U, ∀ i j, t ^ b ∣ (τ g - 1) i j
  tw : ∀ g k, t ^ k ∣ θ g - (1 + t) ^ (ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g).appr k

omit [Algebra ℤ_[p][X] R] [Algebra ℤ_[p][X] O] in
theorem Small.map {U b} (h : Small H τ θ U b t) (x : R →+* O) : Small H (fun g => (τ g).map x) (fun g => x (θ g)) U b (x t) :=
  ⟨by simpa using map_dvd x h.dvd, ⟨by simp [h.mat.one], fun a m b n => by simp [h.mat.mul a m b n], fun i j => by
    rw [← Set.image_singleton, ← Ideal.map_span]; exact IsAdicallyContinuous₂.map (h.mat.cts i j) x⟩,
    fun g m i j => by simpa [Matrix.one_apply] using map_dvd x (h.triv g m i j), fun g k => by simpa using map_dvd x (h.tw g k)⟩

variable (τ θ) in
structure Iso (t : R) : Prop where
  inj : ∀ c ∈ twistedCocycles₃ H τ θ (PolynomialVariableImage p R), cl τ θ T c = 0 → ∃ w, ∀ g ∈ H, t • c g = θ g • τ g *ᵥ w - w
  surj : ∀ c ∈ twistedCocycles₃ H τ θ (PolynomialVariableImage p R), ∀ G : R[X], ∃ y ∈ twistedCocycles₃ H τ θ (PolynomialVariableImage p R), (t • G) • cl τ θ T c = cl τ θ T y

theorem cl_cob {w} (h : ∀ g ∈ H, c g = θ g • τ g *ᵥ w - w) : cl τ θ T c = 0 := by
  rw [← one_smul R[X] (cl τ θ T c), ← (cl τ θ T).map_zero, cl_eq, ← Polynomial.C_1, Polynomial.eval₂_C]
  refine ⟨ιQ p R ∘ w, fun g m => ?_⟩
  simp only [tensorAnnulusAction, Function.comp_apply, act_ιQ]
  exact map_rel (ιQ p R) (u := c g) (v := 0) (z := w) (by simpa using h g m)

theorem exists_iso (h4 : ArtinGalois.AinfAnnulus.AnnulusCohomologyBound p) (h7 : 7 ≤ p) (h1 : @ArtinGalois.FrobeniusAnnulusCircle.Circ178 p _) (h2 : @ArtinGalois.FrobeniusAnnulusCircle.Open178 p _) (h3 : ArtinGalois.AinfAnnulus.AnnulusQuotModPIsoCircle p)
    (o : IsOpen (H : Set (Γ p))) {U : Set (Γ p)} (hU : U ∈ 𝓝 1) (d) : ∃ b ≠ 0, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p][X] R], IsAdicComplete (.span {PolynomialVariableImage p R}) R →
      (∀ a, PolynomialVariableImage p R * a = 0 → a = 0) → ∀ τ θ, Small (d := d) H τ θ U b (PolynomialVariableImage p R) → ∃ m : ℕ, Iso τ θ T (PolynomialVariableImage p R ^ m) := by
  obtain ⟨N, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.inter isOpen_interior) ⟨H.one_mem, mem_interior_iff_mem_nhds.2 hU⟩
  obtain ⟨b, h⟩ := h4 h7 h1 h2 h3 H N o N.isNormal' N.isOpen fun _ m => (sub m).1
  refine ⟨b + 1, by simp, fun R _ _ _ reg τ θ s => ?_⟩
  have dv {k a} (h : PolynomialVariableImage p R ^ k ∣ a) : a ∈ Ideal.span {PolynomialVariableImage p R} ^ k := by rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have l := pow_dvd_pow (PolynomialVariableImage p R) b.le_succ
  obtain ⟨m, inj, surj⟩ := h R reg (l.trans s.dvd) d τ θ s.mat.one s.mat.mul (fun k g m => eventually_all.2 fun i => eventually_all.2 fun j => s.mat.cts i j k g m)
    (fun g m i j => dv (l.trans (s.triv g (interior_subset (sub m).2) i j))) fun g k => dv (s.tw g k)
  have co {c} := isCocycle_iff_mem_twistedCocycles (H := H) (c := c) (t := PolynomialVariableImage p R) (ρ := twistedMatrixAction p R τ θ) (τ := τ) (θ := θ) fun _ _ _ => rfl
  refine ⟨m, fun c z e => inj c (co.2 z) ?_, fun c z G => ?_⟩
  · obtain ⟨w, h⟩ := (cl_zero T).1 ((one_smul R[X] _).trans e)
    exact ⟨w, fun g m => by rw [← h g m, Polynomial.eval₂_one]; exact funext fun _ => (one_mul _).symm⟩
  obtain ⟨y, w, a, b⟩ := surj (G.eval₂ (ιQ p R) (sH p R T) • up (ιQ p R) c) ((isCocycle_iff_mem_twistedCocycles fun g m h => by
    simp only [tensorAnnulusAction, Pi.smul_apply, smul_eq_mul, RingHom.map_mul, act_eval T g m, up_apply, Function.comp_apply, act_ιQ]; rfl).2 (Submodule.smul_mem _ _ (up_mem_cocycles (ιQ p R) z)))
  refine ⟨y, co.1 a, (cl_eq T).2 ⟨w, fun g m => sub_eq_iff_eq_add'.2 (Eq.trans ?_ (b g m))⟩⟩
  rw [Polynomial.eval₂_smul, RingHom.map_pow]; exact funext fun _ => mul_assoc ..

end ArtinSoluble.X.CohomologyInFamilies.AnnulusCohomology
