import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.PolynomialKernels
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.TowerConstituents
open CategoryTheory HomologicalComplex IsLocalRing
variable {A R L L' V : Type} [CommRing A] [CommRing R] {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {u : A}

def Null (u : A) (f : Y ⟶ Y) : Prop := ∀ j, ∃ e : ℕ, u ^ e • homologyMap f j = 0

theorem sandwich (f : Y ⟶ Y) (j) : Y.homologyπ j ≫ homologyMap f j ≫ Y.homologyι j = Y.iCycles j ≫ f.f j ≫ Y.pOpcycles j := by
  rw [homologyι_naturality, homology_π_ι_assoc, p_opcyclesMap]

theorem exists_pair {j} {v : Y.X j} {ℓ : Y.X j →ₗ[A] A} (cyc : (Y.d j (j + 1)).hom v = 0) (co : ℓ ∘ₗ (Y.d (j - 1) j).hom = 0) :
    ∃ (x : Y.homology j) (m : Y.homology j →ₗ[A] A), ∀ f : Y ⟶ Y, m ((homologyMap f j).hom x) = ℓ ((f.f j).hom v) := by
  obtain ⟨a, ha⟩ : ∃ a : ModuleCat.of A A ⟶ _, a ≫ Y.iCycles j = ModuleCat.ofHom (LinearMap.toSpanSingleton A _ v) :=
    ⟨_, Y.liftCycles_i _ (j + 1) (by simp) (by ext; simpa using cyc)⟩
  obtain ⟨b, hb⟩ : ∃ b : _ ⟶ ModuleCat.of A A, Y.pOpcycles j ≫ b = ModuleCat.ofHom ℓ := ⟨_, Y.p_descOpcycles _ (j - 1) (by simp) (ModuleCat.hom_ext co)⟩
  refine ⟨(a ≫ Y.homologyπ j).hom 1, (Y.homologyι j ≫ b).hom, fun f => ?_⟩
  have := a ≫= sandwich f j =≫ b
  simp only [Category.assoc, hb, reassoc_of% ha] at this
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] using congrArg (·.hom 1) this

theorem sub_iso [AddCommGroup V] [Module A V] {op op'} {ρ : L → Module.End A V} (e : Y ≅ Y') (h : ∀ l, op l ≫ e.hom = e.hom ≫ op' l) : Sub Y' op' ρ → Sub Y op ρ := by
  rintro ⟨j, N, π, t, s⟩
  refine ⟨j, N.comap (homologyMap e.hom j).hom, π ∘ₗ (homologyMap e.hom j).hom, ?_, fun l x m => ?_⟩
  · rwa [Submodule.map_comp, Submodule.map_comap_eq_of_surjective ((ModuleCat.epi_iff_surjective _).1 inferInstance)]
  · have := congrArg (fun f : Y ⟶ Y' => (homologyMap f j).hom x) (h l)
    simp only [homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at this
    simp only [Submodule.mem_comap, LinearMap.comp_apply, this]
    exact s l _ m

theorem sub_congr [AddCommGroup V] [Module A V] {op op'} {ρ : L → Module.End A V} (e : Y ≅ Y') (h : ∀ l, op l ≫ e.hom = e.hom ≫ op' l) : Sub Y' op' ρ ↔ Sub Y op ρ :=
  ⟨sub_iso e h, sub_iso e.symm fun l => by rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, e.inv_hom_id_assoc]⟩

variable [IsNoetherianRing A]

theorem fg_range {P E : Type} [AddCommGroup P] [Module A P] [AddCommGroup E] [Module A E] (h : Sh.Perf u Y) (op : P →ₗ[A] (Y ⟶ Y)) (Φ : P →ₗ[A] E)
    (z : ∀ f, Null u (op f) → Φ f = 0) : (LinearMap.range Φ).FG := by
  obtain ⟨r, h⟩ := h
  choose k c un a b s t e using h
  let m : P →ₗ[A] ∀ j : r.support, Module.End A (Fin (r j) → A) := ⟨⟨fun f j => (t j ≫ (op f).f j ≫ s j).hom, fun _ _ => by funext j; simp⟩, fun _ _ => by funext j; simp⟩
  have : IsNoetherian A (P ⧸ LinearMap.ker m) := isNoetherian_of_linearEquiv m.quotKerEquivRange.symm
  rw [← (LinearMap.ker m).range_liftQ Φ fun f hf => z f fun j => ⟨k j + k j, ?_⟩]
  · exact Submodule.fg_range _
  have z : t j ≫ (op f).f j ≫ s j = 0 := by
    by_cases q : r j = 0
    · exact ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun i => (i.cast q).elim0)
    · exact ModuleCat.hom_ext (congrFun (LinearMap.mem_ker.1 hf) ⟨j, Finsupp.mem_support_iff.2 q⟩)
  have e := e j
  rw [(RingHom.injective_iff_ker_eq_bot (RingHom.id A)).1 Function.injective_id, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at e
  have w : Y.iCycles j ≫ (s j ≫ t j) ≫ (op f).f j ≫ (s j ≫ t j) ≫ Y.pOpcycles j = 0 := by simp [reassoc_of% z]
  have d : Y.d (j - 1) j ≫ (op f).f j ≫ Y.pOpcycles j = 0 := by rw [← (op f).comm_assoc, d_pOpcycles, Limits.comp_zero]
  rw [← cancel_mono (Y.homologyι j), ← cancel_epi (Y.homologyπ j), Linear.smul_comp, Linear.comp_smul, sandwich]
  have un : IsUnit (c j) := un j
  rw [← e] at w
  simpa [d, smul_comm (u ^ k j) (c j), un.smul_eq_zero, pow_add, mul_smul] using w

def toPol (ι : A →+* R) (t : L' → R) : Pol A (L ⊕ L') →+* Pol R L := ev ι (Sum.elim (X R) fun a => algebraMap R _ (t a))

omit [IsNoetherianRing A] in
theorem ev_toPol {k B : Type} [CommRing k] [Ring B] [Algebra k B] (g : R →+* k) (ρ : L → B) (ι : A →+* R) (t : L' → R) :
    (ev g ρ).comp (toPol ι t) = ev (g.comp ι) (Sum.elim ρ fun a => g (t a) • 1) := ext (fun _ => by simp only [toPol, RingHom.comp_apply, ev_C]) (by
  rintro (l | l) <;> simp only [toPol, RingHom.comp_apply, ev_C, ev_X, Sum.elim_inl, Sum.elim_inr, ← Algebra.algebraMap_eq_smul_one])

theorem finite_quot [Algebra A R] (h : Sh.Perf u Y) (op : L ⊕ L' → End Y) (t : L' → R) (N : Ideal (Pol R L)) [N.IsTwoSided]
    (z : ∀ f, Null u (ev (.id A) op f : End Y) → toPol (algebraMap A R) t f ∈ N) :
    Module.Finite R (_ ⧸ N) ∧ ∃ B : Subalgebra A (R ⧸ centre N), B.toSubmodule.FG ∧ ∀ a, Ideal.Quotient.mk _ (t a) ∈ B := by
  let Φ : Pol A (L ⊕ L') →ₐ[A] _ ⧸ N := (Ideal.Quotient.mkₐ A N).comp ⟨toPol (algebraMap A R) t, fun _ => ev_C _⟩
  have hΦ (l) : Φ (X A l) = Ideal.Quotient.mk N (Sum.elim (X R) (fun a => algebraMap R _ (t a)) l) := congrArg (Ideal.Quotient.mk N) (ev_X l)
  have fg : Φ.range.toSubmodule.FG := fg_range h (⟨ev (.id A) op, fun _ => ev_C _⟩ : _ →ₐ[A] End Y).toLinearMap Φ.toLinearMap fun f n => Ideal.Quotient.eq_zero_iff_mem.2 (z f n)
  constructor
  · have top : Algebra.adjoin R (Φ.range.toSubmonoid : Set (_ ⧸ N)) = ⊤ := Algebra.eq_top_iff.2 (Ideal.Quotient.mk_surjective.forall.2 fun f => by
      induction f using ind with
      | C r => exact Subalgebra.algebraMap_mem _ r
      | X l => exact Algebra.subset_adjoin ⟨_, hΦ (.inl l)⟩
      | add _ _ a b => exact add_mem a b
      | mul _ _ a b => exact mul_mem a b)
    obtain ⟨s, e⟩ := fg
    refine ⟨s, ?_⟩
    rw [← Submodule.span_span_of_tower A, e, ← Algebra.top_toSubmodule, ← top, Algebra.adjoin_eq_span, Submonoid.closure_eq]; rfl
  · let j : R ⧸ centre N →ₐ[A] _ ⧸ N := ⟨Ideal.quotientMap N (algebraMap R _) le_rfl, fun _ => rfl⟩
    exact ⟨Φ.range.comap j, Submodule.fg_of_fg_map_injective j.toLinearMap (Ideal.quotientMap_injective (I := N) (f := algebraMap R _)) (fg.of_le (Submodule.map_le_iff_le_comap.2 fun _ => id)),
      fun a => ⟨_, hΦ (.inr a)⟩⟩

omit [IsNoetherianRing A] in
theorem noeth_of_vars {O σ : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [Algebra A (Ser O σ)] {r : ℕ} (ι : Ser O (Fin r) →ₐ[O] Ser O σ) (hι : ∀ a, ∃ x, algebraMap A _ a = ι x)
    {I : Ideal (Ser O σ)} {B : Submodule A (_ ⧸ I)} (fg : B.FG) (h : ∀ i, Ideal.Quotient.mk I (Ser.X O i) ∈ B) : IsNoetherianRing (_ ⧸ I) := by
  obtain rfl | ne := eq_or_ne I ⊤
  · infer_instance
  obtain ⟨m, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left v
  obtain ⟨f, hf⟩ := AnalyticLocalRing.ex (O := O) (Sum.elim (fun k => ι (Ser.X O k)) fun k => v k - algebraMap O _ (Ser.const O (v k)))
    (Sum.rec (fun k u => Ser.X_mem k (.of_map ι _ u)) fun _ => Ser.sub_const_mem_max _)
  obtain ⟨e, he⟩ := AnalyticLocalRing.ex (O := O) (fun k => Ser.X O (.inl k : Fin r ⊕ Fin m)) fun _ => Ser.X_mem _
  obtain rfl := Ser.hom_ext (f.comp e) ι fun k => by simp [he, hf]
  have : ∀ i : σ, Ideal.Quotient.mk I (Ser.X O i) ∈ ((Ideal.Quotient.mkₐ O I).comp f).range := fun i => by
    refine Submodule.span_induction (Set.forall_mem_range.2 fun k => ⟨Ser.X O (.inr k) + algebraMap O _ (Ser.const O (v k)), by simp [hf]⟩) (zero_mem _) (fun _ _ _ _ => add_mem) ?_ (h i)
    rintro a y - k
    obtain ⟨x, q⟩ := hι a
    rw [Algebra.smul_def]; exact mul_mem ⟨e x, congrArg (Ideal.Quotient.mk I) q.symm⟩ k
  choose x hx using this
  replace hx (i) : f (x i) - Ser.X O i ∈ I := Ideal.Quotient.eq.1 (hx i)
  obtain ⟨g, hg⟩ := AnalyticLocalRing.ex (O := O) x fun i (u : IsUnit _) => (Submodule.sub_mem_iff_left _ (Ser.X_mem i)).1 (le_maximalIdeal ne (hx i)) (u.map f)
  have : IsNoetherianRing (Ser O (Fin r ⊕ Fin m)) := isNoetherianRing_of_ringEquiv _ (Ser.exists_equiv (O := O)).choose.symm.toRingEquiv
  exact isNoetherianRing_of_surjective _ _ ((Ideal.Quotient.mk I).comp f.toRingHom) (Ideal.Quotient.mk_surjective.forall.2 fun y =>
    ⟨g y, Ideal.Quotient.eq.2 (Ser.sub_mem (f.comp g) (.id _ _) (fun i => by simpa [hg] using hx i) y)⟩)

end ArtinAllFields.EF.RankInduction₂.Purity₃.TowerConstituents
