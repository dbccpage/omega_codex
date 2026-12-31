import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.AlternatingCochains
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.LebesgueNumber
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.SimplicialFan
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.FineCones
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.BumpFunction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.TupleChains
import Gln.ArtinConjecture.GaloisFields.Analysis.RelativeWhitneyForms.HomologousCaps
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.RelativeCycle
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.IntegralFunctional
noncomputable section
namespace ArtinSoluble.L.FE
open Filter Topology ArtinGalois.Z
open scoped Classical
open ArtinSoluble.Z.K (cob)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {c c' : ℝ} {A : Type} [AddCommGroup A]

namespace CycleVanishing
open ArtinSoluble.Z.K (prism)
variable {f : List X.Z → A}

theorem adm_le (h : Adm X c' f) (l : c ≤ c') : Adm X c f := ⟨⟨h.inv, fun s o b => h.bdc s o (ArtinGaloisProofs.RelativeWhitneyForms.boundaryCondition_of_le l b)⟩, h.coboundaryEqZero⟩

theorem tag_eq {σ : Simplex₂ X} (h : Ok X (.ofFn σ)) (i) : (σ i).1 ∈ X.cone ∧ (σ i).2 = X.tag σ := by
  obtain ⟨b, h⟩ := h
  rw [List.forall_mem_ofFn_iff] at h
  exact ⟨(h i).1, by rw [Setup.tag, dif_pos i.pos, (h _).2, (h _).2]⟩

theorem barycentric_map (g) (s : List X.Z) : X.Bdc c (s.map (X.vertexAction₂ g)).toFinset ↔ X.Bdc c s.toFinset := by
  induction s using List.ofFnRec with | h n t => convert ArtinGaloisProofs.RelativeWhitneyForms.bdc_image_vact_iff (c := c) g t using 2 <;> ext <;> simp

theorem short_of_barycentric (std : X.Std) {s z} (h : X.Bdc c s) (m : z ∈ s) : X.Short c z := by
  obtain ⟨a, e, v, n, l, h⟩ := h
  obtain ⟨y, b⟩ := z
  obtain rfl : b = _ := e _ m
  refine ⟨v, n, fun w i => ?_, h y (subset_convexHull _ _ (Finset.mem_image_of_mem Prod.fst m))⟩
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul X.U a
  obtain ⟨k, hk⟩ := inv_mem (std u u.2 w)
  rw [e, MonoidHom.map_mul, mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec, ← hk]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ =>
    (norm_mul_le_of_le (Valued.toNormedField.norm_le_one_iff.2 (k.val i j).2) (l w j)).trans_eq (one_mul _)

theorem prism_map {I : Type} {e v : I → I} (h : ∀ z, v (e z) = e (v z)) (f : List I → A) (s : List I) :
    prism id v f (s.map e) = prism id v (fun t => f (t.map e)) s := by
  induction s generalizing f <;> simp [ArtinSoluble.Z.K.prism, Function.comp_def, *]

theorem ev_map (std : X.Std) {D} (h : Cyc X c D) {v : X.Z → X.Z} (eqv : ∀ g z, v (X.vertexAction₂ g z) = X.vertexAction₂ g (v z))
    (near : ∀ σ ∈ D.support, ∀ s : List X.Z, (∀ z ∈ s, ∃ i, z = σ i ∨ z = v (σ i)) → Ok X s ∧ ∀ i, X.Short c (σ i) → X.Bdc c' s.toFinset)
    (hf : Adm X c' f) : (ev D fun s => f (s.map v)) = ev D f := by
  refine sub_eq_zero.1 (.trans ?_ (h.stokes (h := fun s => if X.Bdc c s.toFinset then 0 else prism id v f s)
    ⟨fun g s => by simp only [barycentric_map, prism_map (eqv g), hf.inv], fun _ _ b => if_pos b⟩))
  rw [ev, ev, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ m => ?_
  have nr {t s : List X.Z} (sub : t ⊆ .ofFn σ) (k : ∀ z ∈ s, ∃ x ∈ t, z = id x ∨ z = v x) := near σ m s fun z n => by
    obtain ⟨x, a, b⟩ := k z n
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (sub a)
    exact ⟨i, b⟩
  have z : prism id v (cob f) (.ofFn σ) = 0 := ArtinSoluble.Z.K.prism_mem (S := (⊥ : AddSubgroup A)) fun s k l =>
    hf.coboundaryEqZero s (nr (List.Subset.refl _) k).1 (by rw [l, List.length_ofFn])
  rw [ArtinSoluble.Z.K.cob_congr (c' := prism id v f), ArtinSoluble.Z.K.cob_prism, z, sub_zero, List.map_id, smul_sub]
  refine fun t sub _ => ite_eq_right_iff.2 fun b => .symm ?_
  obtain _ | ⟨x, t⟩ := t
  · rfl
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (sub List.mem_cons_self)
  exact ArtinSoluble.Z.K.prism_mem (S := (⊥ : AddSubgroup A)) fun s k _ => hf.bdc s (nr sub k).1 ((nr sub k).2 i (short_of_barycentric std b (by simp)))

variable (X) in
theorem exists_rep : ∃ r : Simplex₂ X → Simplex₂ X, (∀ σ, ∃ g, ArtinGalois.SmallTriangulationOrientation.tr X g σ = r σ) ∧ ∀ g σ, r (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = r σ := by
  let S : Setoid (Simplex₂ X) := ⟨fun σ τ => ∃ g, ArtinGalois.SmallTriangulationOrientation.tr X g τ = σ, fun _ => ⟨1, funext fun _ => ArtinGaloisProofs.RelativeCycle.vertexAction_one ..⟩,
    by rintro _ _ ⟨g, rfl⟩; exact ⟨g⁻¹, funext fun _ => ArtinGaloisProofs.RelativeWhitneyForms.vertexAction_inv_cancel₂ ..⟩,
    by rintro _ _ _ ⟨g, rfl⟩ ⟨h, rfl⟩; exact ⟨g * h, funext fun _ => ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂ ..⟩⟩
  exact ⟨fun σ => (Quotient.mk S σ).out, Quotient.mk_out (s := S), fun g σ => congrArg _ (Quotient.sound ⟨g, rfl⟩)⟩

end CycleVanishing

open CycleVanishing in
theorem Cyc.ev_eq_zero (std : X.Std) (pos : 0 < c) (lt : c < c') {D o} (h : Cyc X c D)
    (int : ∀ f, Test X c f → ∑ σ ∈ D.support, D σ • ArtinGalois.ConeIntegralRelativeDegree.SimplexConeIntegral X o f σ = 0) {f : List X.Z → A} (hf : Adm X c' f) : ev D f = 0 := by
  obtain ⟨c₁, l, l'⟩ := exists_between lt
  obtain ⟨ε, ε0, fine, fine'⟩ := (eventually_mem_nhdsWithin.and ((eventually_fine std pos l).and (eventually_fine std (pos.trans l) l'))).exists
  obtain ⟨T, v, tri, fn, eqv, loc⟩ := exists_vertex std o ε0
  choose! ρ mem cl tag loc using loc
  choose! O _ nh bd using fine
  obtain ⟨E, cE, small, eq⟩ := h.exists_small std (fun z => O (ρ z) ∩ {y | v (y, z.2) ∈ Set.range (ρ z)})
    fun z m => inter_mem (nh _ (fn _ (mem z m)) _ m (cl z m)) (loc z m)
  replace small (σ) (m : σ ∈ E.support) : ∃ ρ ∈ T, ∀ i, (σ i).1 ∈ O ρ ∧ (σ i).2 = X.tag ρ ∧ v (σ i) ∈ Set.range ρ := by
    obtain ⟨z, m, k⟩ := small σ m
    exact ⟨ρ z, mem z m, fun i => ⟨(k i).1.1, (k i).2.trans (tag z m).symm, by have := (k i).1.2; rwa [← (k i).2] at this⟩⟩
  have move {A : Type} [AddCommGroup A] {f : List X.Z → A} (hf : Adm X c₁ f) := ev_map (hf := hf) std cE eqv fun σ m s k => by
    obtain ⟨ρ, t, n⟩ := small σ m
    refine ⟨⟨X.tag ρ, fun z a => ?_⟩, fun i sh => bd ρ (fn ρ t) _ (n i).1 (by rwa [← (n i).2.1]) _ fun z a => ?_⟩
    · obtain ⟨i, rfl | rfl⟩ := k z a
      · exact ⟨(tag_eq (cE.ok σ m) i).1, (n i).2.1⟩
      · obtain ⟨j, e⟩ := (n i).2.2; rw [← e]; exact tag_eq (tri.ok ρ t) j
    · obtain ⟨i, rfl | rfl⟩ := k z (List.mem_toFinset.1 a)
      exacts [.inr ⟨(n i).1, (n i).2.1⟩, .inl (n i).2.2]
  obtain ⟨r, orb, inv⟩ := exists_rep X
  have (σ) (m : σ ∈ E.support) : ∃ (ρ : Simplex₂ X) (n : ℤ), (ρ ∈ T ∧ r ρ = ρ) ∧ ∀ (A : Type) [AddCommGroup A] (f : List X.Z → A), Adm X c₁ f → Alt X f →
      f ((List.ofFn σ).map v) = n • f (.ofFn ρ) := by
    obtain ⟨ρ, t, n⟩ := small σ m
    choose u hu using fun i => (n i).2.2
    obtain ⟨g, e⟩ := orb ρ
    refine ⟨r ρ, if h : u.Bijective then (Equiv.Perm.sign (Equiv.ofBijective u h) : ℤ) else 0,
      ⟨e ▸ tri.inv g ρ t, (congrArg r e).symm.trans (inv g ρ)⟩, fun A _ f a alt => ?_⟩
    rw [← e, show List.ofFn (ArtinGalois.SmallTriangulationOrientation.tr X g ρ) = (List.ofFn ρ).map (X.vertexAction₂ g) from List.map_ofFn.symm, a.inv, List.map_ofFn, ← show ρ ∘ u = v ∘ σ from funext hu]
    split_ifs with b
    · exact (alt ρ (tri.ok ρ t)).2 (.ofBijective u b)
    · rw [zero_smul]
      exact (alt _ ⟨_, List.forall_mem_ofFn_iff.2 fun i => tag_eq (tri.ok ρ t) (u i)⟩).1 fun i => b (Function.Injective.of_comp (f := ρ) i).bijective_of_finite
  choose! τ n rep val using this
  obtain ⟨R, a, rep, sum⟩ : ∃ (R : Finset (Simplex₂ X)) (a : Simplex₂ X → ℤ), (∀ ρ ∈ R, ρ ∈ T ∧ r ρ = ρ) ∧
      ∀ (A : Type) [AddCommGroup A] (f : List X.Z → A), Adm X c₁ f → Alt X f → ∑ ρ ∈ R, a ρ • f (.ofFn ρ) = ev D f := by
    refine ⟨E.support.image τ, fun ρ => ∑ σ ∈ E.support with τ σ = ρ, E σ * n σ, Finset.forall_mem_image.2 rep, fun A _ f a alt => ?_⟩
    rw [← eq (adm_le a l.le), ← move a]
    refine Finset.sum_image' _ fun _ _ => Finset.sum_smul.trans (Finset.sum_congr rfl fun σ m => ?_)
    rw [Finset.mem_filter] at m
    rw [mul_smul, ← m.2, ← val σ m.1 A f a alt]
  obtain ⟨f', ad, alt, e⟩ := hf.exists_alt std
  rw [← e D ⟨h.ok, fun k => h.stokes ⟨k.inv, fun s o b => k.bdc s o (ArtinGaloisProofs.RelativeWhitneyForms.boundaryCondition_of_le lt.le b)⟩⟩, ← sum A f' (adm_le ad l'.le) alt]
  refine Finset.sum_eq_zero fun ρ m => ?_
  have t := (rep ρ m).1
  by_cases! sh : ∃ y ∈ X.openSimplexCone ρ, X.Short c₁ (y, X.tag ρ)
  · obtain ⟨y, k, sh⟩ := sh
    obtain ⟨O, sub, -, bd⟩ := fine' ρ (fn ρ t)
    rw [ad.bdc _ (tri.ok ρ t) (bd y (sub k) sh _ fun z m => .inl (List.mem_ofFn.1 (List.mem_toFinset.1 m))), smul_zero]
  obtain ⟨b, test, ne, only⟩ := tri.exists_bump std (pos.trans l) t sh
  obtain ⟨I, ad, alt, e⟩ := test.exists_adm std (pos.trans l) o
  have := sum ℂ I ad alt
  simp only [ev, e] at this
  rw [int b ⟨test.cont, test.inv, fun z ⟨v, a, b, d⟩ => test.short z ⟨v, a, b, d.trans l⟩⟩, Finset.sum_eq_single_of_mem ρ m] at this
  · rw [(smul_eq_zero.1 this).resolve_right ne, zero_smul]
  refine fun σ k n => smul_eq_zero_of_right _ (by_contra fun z => n ?_)
  obtain ⟨g, e⟩ := only σ (rep σ k).1 z
  rw [← (rep σ k).2, ← e, inv, (rep ρ m).2]

end ArtinSoluble.L.FE
