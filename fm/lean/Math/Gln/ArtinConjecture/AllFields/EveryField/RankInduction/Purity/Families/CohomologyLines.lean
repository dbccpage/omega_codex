import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.IteratedCone
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PartBaseChange
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
open CategoryTheory HomologicalComplex Function Ex
open ArtinAllFields.OperatorCalculus (tens Htpy)
variable {R B : Type} [CommRing R] [CommRing B] {Y : ArtinAllFields.OperatorCalculus.Cx R} {j : ℤ}

theorem homologyMap_add₂ (f g : Y ⟶ Y) : hm j (f + g) = hm j f + hm j g := map_add (Sh.OperatorProjectors.hAlg j Y) f g
theorem homologyMap_sub₃ (f g : Y ⟶ Y) : hm j (f - g) = hm j f - hm j g := map_sub (Sh.OperatorProjectors.hAlg j Y) f g
theorem homologyMap_smul₆ (r : R) (f : Y ⟶ Y) : hm j (r • f) = r • hm j f := map_smul (Sh.OperatorProjectors.hAlg j Y) r f

def Cls (x : Y.X j) (z : Y.homology j) : Prop := ∃ c, (Y.iCycles j).hom c = x ∧ (Y.homologyπ j).hom c = z

theorem exists_cycle (z : Y.homology j) : ∃ x, Cls x z ∧ (Y.d j (j + 1)).hom x = 0 :=
  ((ModuleCat.epi_iff_surjective (Y.homologyπ j)).1 inferInstance z).elim fun c e => ⟨_, ⟨c, rfl, e⟩, congrArg (·.hom c) (Y.iCycles_d j (j + 1))⟩

namespace Cls
variable {x x' : Y.X j} {z z' : Y.homology j}
theorem zero : Cls (0 : Y.X j) 0 := ⟨0, map_zero _, map_zero _⟩
theorem smul (r : R) : Cls x z → Cls (r • x) (r • z) := fun ⟨c, h⟩ => ⟨r • c, by simp [h]⟩
theorem map (f : Y ⟶ Y) : Cls x z → Cls ((f.f j).hom x) (hm j f z) := by
  rintro ⟨c, rfl, rfl⟩; exact ⟨(cyclesMap f j).hom c, congrArg (·.hom c) (cyclesMap_i f j), congrArg (·.hom c) (homologyπ_naturality f j).symm⟩
theorem eq (h : Cls x z) (h' : Cls x' z') (y) (e : (Y.d (j - 1) j).hom y = x - x') : z = z' := by
  obtain ⟨c, rfl, rfl⟩ := h; obtain ⟨c', rfl, rfl⟩ := h'
  rw [← map_sub, ← Y.toCycles_i] at e
  rw [← sub_eq_zero, ← map_sub, ← (ModuleCat.mono_iff_injective (Y.iCycles j)).1 inferInstance e]
  exact congrArg (·.hom y) (Y.toCycles_comp_homologyπ _ j)
end Cls

theorem of_rankAt {f : Y ⟶ Y} {r} (h : ArtinAllFields.OperatorCalculus.RankAt (.id R) f j r) : ∃ (a : _ →ₗ[R] _) (b : _ →ₗ[R] _) (s : _ →ₗ[R] Fin r → R) (t : _ →ₗ[R] _),
    t ∘ₗ s = (f.f j).hom - (Y.d (j - 1) j).hom ∘ₗ a - b ∘ₗ (Y.d j (j + 1)).hom := by
  obtain ⟨_, ⟨u, rfl⟩, a, b, s, t, m⟩ := h
  rw [show RingHom.ker (RingHom.id R) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at m
  exact ⟨u⁻¹.val • a.hom, u⁻¹.val • b.hom, s.hom, u⁻¹.val • t.hom, LinearMap.ext fun x => by simpa [smul_sub, smul_smul] using congrArg (u⁻¹.val • ·.hom x) m.symm⟩

theorem rank_ker {f : Y ⟶ Y} {r} (h : ArtinAllFields.OperatorCalculus.RankAt (.id R) f j r) : ∃ s : _ →ₗ[R] Fin r → R, ∀ c, s c = 0 → hm j f ((Y.homologyπ j).hom c) = 0 := by
  obtain ⟨a, b, s, t, e⟩ := of_rankAt h
  refine ⟨s ∘ₗ (Y.iCycles j).hom, fun c (z : s _ = 0) => (Cls.map f ⟨c, rfl, rfl⟩).eq .zero (a ((Y.iCycles j).hom c)) (Eq.symm ?_)⟩
  have : (Y.d j (j + 1)).hom ((Y.iCycles j).hom c) = 0 := congrArg (·.hom c) (Y.iCycles_d j (j + 1))
  simpa [z, this, sub_eq_zero] using LinearMap.congr_fun e.symm ((Y.iCycles j).hom c)

theorem noeth_of [IsNoetherianRing R] {r} (h : ArtinAllFields.OperatorCalculus.RankAt (.id R) (𝟙 Y) j r) : IsNoetherian R (Y.homology j) := by
  obtain ⟨s, k⟩ := rank_ker h
  have := Module.Finite.equiv s.quotKerEquivRange.symm
  have := Module.Finite.of_surjective (s.ker.liftQ (Y.homologyπ j).hom fun c e => by simpa using k c e) fun z => (exists_cycle z).elim fun _ ⟨⟨c, _, e⟩, _⟩ => ⟨s.ker.mkQ c, e⟩
  infer_instance

theorem of_vec (c : Vec Y j) : ∃ (v : Y.homology j) (l : Y.homology j →ₗ[R] R), l v = 1 ∧ (∀ f, l (hm j f v) = c.val f) ∧
    ∀ e, c.IsProj e → (∀ z, hm j e z = l z • v) ∧ ∀ i > j, hm i e = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, Cls c.v v := ⟨_, _, (congrArg (·.hom 1)
    (Y.liftCycles_i (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ c.v)) (j + 1) (by simp) (by ext; simpa using c.cyc))).trans (one_smul R _), rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : _ →ₗ[R] R, ∀ {x z}, Cls x z → l z = c.ℓ x := by
    obtain ⟨l, e⟩ : ∃ l, Y.homologyπ j ≫ l = Y.iCycles j ≫ ModuleCat.ofHom c.ℓ :=
      ⟨Y.homologyι j ≫ Y.descOpcycles (ModuleCat.ofHom c.ℓ) (j - 1) (by simp) (ModuleCat.hom_ext c.cocyc), by simp⟩
    exact ⟨l.hom, by rintro _ _ ⟨x, rfl, rfl⟩; exact congrArg (·.hom x) e⟩
  refine ⟨v, l, (hl hv).trans c.one, fun f => hl (hv.map f), fun e ⟨up, a, b, k⟩ => ⟨fun z => ?_, fun i lt => LinearMap.ext fun z => ?_⟩⟩ <;> obtain ⟨x, h, d⟩ := exists_cycle z
  · exact (h.map e).eq (hv.smul _) (a.hom x) (by simp [k, d, hl h])
  · obtain ⟨c, -, rfl⟩ := h; exact (rank_ker (up i lt)).choose_spec c (Subsingleton.elim ..)

theorem exists_fg {ψ : R →+* B} {u r} (h : Sh.Betti u Y r) (un : IsUnit (ψ u)) (c : Vec ((tens ψ).cx.obj Y) j) :
    letI := ψ.toAlgebra; ∃ N : Submodule R B, N.FG ∧ ∀ f, c.val ((tens ψ).cx.map f) ∈ N := by
  let := ψ.toAlgebra
  obtain ⟨v, ℓ, cy, co, va⟩ := ThetaCoefficients.exists_pair c
  obtain ⟨k, h⟩ := h j
  obtain ⟨a, b, s, t, e⟩ := of_rankAt h
  obtain ⟨U, hU⟩ : IsUnit (algebraMap R B (u ^ k)) := by rw [map_pow]; exact un.pow k
  replace e (x) (z : (Y.d j (j + 1)).hom.baseChange B x = 0) : t.baseChange B (s.baseChange B x) = U.val • x - (Y.d (j - 1) j).hom.baseChange B (a.baseChange B x) := by
    rw [hU, algebraMap_smul]; simpa [LinearMap.baseChange_comp, z] using congrArg (LinearMap.baseChange B · x) e
  obtain ⟨L, hL⟩ : ∃ L : Module.End R (Fin (r j) → R) →ₗ[R] B, ∀ m, L m = ℓ (t.baseChange B (m.baseChange B (s.baseChange B v))) :=
    ⟨⟨⟨fun m => ℓ (t.baseChange B (m.baseChange B (s.baseChange B v))), by simp⟩, by simp⟩, fun _ => rfl⟩
  refine ⟨_, Submodule.fg_range (U⁻¹.val • U⁻¹.val • L), fun f => ⟨s ∘ₗ (f.f j).hom ∘ₗ t, ?_⟩⟩
  simp only [LinearMap.smul_apply, hL, va, LinearMap.baseChange_comp, LinearMap.comp_apply, e v cy]
  rw [e _ (by rw [ThetaCoefficients.d_comm]; simp [cy, ThetaCoefficients.dd])]; simp [← ThetaCoefficients.d_comm, co]

variable {Ω : Type*} (X : OrdinaryComplexParts R Ω) (e : Ω →₀ R)

theorem homologyMap_act : hm j (X.act e) = ∑ T ∈ e.support, e T • hm j (X.op T) := (map_sum (Sh.OperatorProjectors.hAlg j X.X) _ e.support).trans (Finset.sum_congr rfl fun _ _ => homologyMap_smul₆ ..)

variable (j) in
structure Top (I : Set R) (val : Ω → R) : Prop where
  above : ∀ i > j, ∀ z, hm i (X.act e) z = 0
  idem : ∀ z, hm j (X.act e) (hm j (X.act e) z) = hm j (X.act e) z
  kill : ∀ r ∈ I, ∀ z, r • hm j (X.act e) z = 0
  val : ∀ T z, hm j (X.act e) (hm j (X.op T) (hm j (X.act e) z)) = val T • hm j (X.act e) z

variable {X e} {X' : OrdinaryComplexParts R Ω}

theorem vec_eqv (h : X.Eqv X') (c : Vec X.X j) : ∃ c' : Vec X'.X j, ∀ T, c'.val (X'.op T) = c.val (X.op T) := by
  obtain ⟨e, -, k⟩ := h
  exact ⟨⟨_, _, InductionComplexes.cyc c e.hom, InductionComplexes.cocyc c e.inv, (ThetaCoefficients.val_htpy c e.homotopyHomInvId).trans c.one⟩,
    fun T => (ThetaCoefficients.val_htpy c ((k T).some.compLeft e.hom)).trans (ThetaCoefficients.val_htpy c (e.homotopyHomInvId.compRightId (X.op T)))⟩

theorem Top.eqv {I val} (t : Top j X e I val) (h : X.Eqv X') : Top j X' e I val := by
  choose f k using of_eqv h
  replace k (i T z) : hm i (X'.op T) (f i z) = f i (hm i (X.op T) z) := (k i T z).symm
  have a (i z) : hm i (X'.act e) (f i z) = f i (hm i (X.act e) z) := by simp [homologyMap_act, k]
  constructor <;> simp only [(f _).surjective.forall, a, k, ← map_smul (f _), t.idem, t.val] <;> simp +contextual only [t.above, t.kill, map_zero, implies_true]

theorem top_of [IsLocalRing R] {I val} (h : X.Resolves e j I val) (f : R →+* B) : Top j (X.bc f) (emap f e) (f '' I) (f ∘ val) := by
  obtain ⟨m, res, hv⟩ := h
  have cy (x) : x ∈ CyclicPatchedModules.cyc m.P ⊥ j := OrdinaryComplexParts.cyc_bot.2 ((res.bd _ (lt_add_one j)).elim ..)
  have key {i} (u : m.P ⟶ m.P) (r : R) (h : ∀ x, u.f i x - r • x ∈ CyclicPatchedModules.boundary₂ m.P ⊥ i) (z) : hm i ((tens f).cx.map u) z = f r • z := by
    obtain ⟨x, c, -⟩ := exists_cycle z
    let := f.toAlgebra
    have k (x) : ((u.f i).hom.baseChange B - algebraMap R B r • 1 : Module.End B _) x ∈ ((m.P.d (i - 1) i).hom.baseChange B).range := by
      induction x with
      | zero => simp
      | add _ _ a b => rw [map_add]; exact add_mem a b
      | tmul b x => obtain ⟨y, e : (m.P.d (i - 1) i).hom y = _⟩ := OrdinaryComplexParts.mem_boundaries_bot_iff₄.1 (h x); exact ⟨b ⊗ₜ y, by simp [e, TensorProduct.tmul_sub]⟩
    exact (k x).elim ((c.map ((tens f).cx.map u)).eq (c.smul (f r)))
  have a (i z) : hm i ((X.bc f).act (emap f e)) z = hm i ((tens f).cx.map m.ι) (hm i ((tens f).cx.map m.π) z) := by
    rw [OrdinaryComplexParts.act_baseChange, ← homologyMap_comp_apply₃, ← Functor.map_comp, homologyMap_eq_of_homotopy₃ (OrdinaryComplexParts.homotopic_tens_map m.πι f)]
  have b (z) : hm j ((tens f).cx.map m.π) (hm j ((tens f).cx.map m.ι) z) = z := by
    rw [← homologyMap_comp_apply₃, ← Functor.map_comp, homologyMap_eq_of_homotopy₃ (OrdinaryComplexParts.homotopic_tens_map m.ιπ f), CategoryTheory.Functor.map_id, homologyMap_id₂]; rfl
  have kl {i} (r : R) (h : ∀ x : m.P.X i, r • x ∈ CyclicPatchedModules.boundary₂ m.P ⊥ i) (z) : f r • hm i ((X.bc f).act (emap f e)) z = 0 := by
    rw [a, ← map_smul, ← key 0 r (by simpa using h), key 0 0 (by simp), f.map_zero, zero_smul, map_zero]
  refine ⟨fun i l z => ?_, fun z => by simp only [a, b], Set.forall_mem_image.2 fun r mr => kl r fun x => ?_, fun T z => ?_⟩
  · simpa only [map_one, one_smul] using kl 1 (fun x => by simp [(res.bd i l).elim x 0]) z
  · obtain ⟨v, -, g, an⟩ := res.line.gen
    obtain ⟨s, k⟩ := g x (cy x)
    simpa [smul_sub, smul_smul] using add_mem (Submodule.smul_mem _ r k) ((an _).2 (I.mul_mem_right s mr))
  · have := key _ _ fun x => hv T x (cy x)
    simp only [Functor.map_comp, homologyMap_comp_apply₃] at this
    simp only [a, this, map_smul]; rfl

end ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
