import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.OperatorCongruence
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Summand
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.PatchingPoints
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
variable {p j : ℕ} [Fact p.Prime] [NeZero j] {Γ J K O R ι κ α : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [SmallCategory J]
  [SmallCategory K] {G : Grid Γ J} [Field κ] [CharP κ p] [PerfectRing κ p]

instance TruncatedWittQuotient.pComplete (P : Type) [CommRing P] : PComplete p (TruncatedWittQuotient p j P) := .of_isNilpotent ⟨j, TruncatedWittQuotient.p_pow ..⟩

theorem scalar_linearComplexDiagram {A B : Type} [CommRing A] [CommGroup B] [Algebra (ZMod p) A] (β : B →* A) (X : LinearComplexDiagram A J) : Pat.Scalar β (X.cx p β) :=
  fun c e j (x : X.obj j.1) => show (c.sum fun b n => n • β b • X.map (𝟙 _) x) = 0 by
    simp only [X.map_id, ← smul_assoc, Finsupp.sum, ← Finset.sum_smul]; exact smul_eq_zero_of_left e x

theorem act_nil (c) {r : Iwasawa (TruncatedWittQuotient p j κ) Γ} (h : ¬ IsUnit r) : IsNilpotent (G.act _ c r) := by
  let I := RingHom.ker (G.act (TruncatedWittQuotient p j κ) c)
  suffices r ∈ I.radical from this.imp fun n e => (map_pow ..).symm.trans e
  have hp : ↑p ∈ I.radical := ⟨j, by rw [← map_natCast (algebraMap (TruncatedWittQuotient p j κ) _), ← map_pow, TruncatedWittQuotient.p_pow]; simp⟩
  obtain ⟨a, e⟩ := ((TruncatedWittQuotient.isThick p j κ).ker (aug _ _ r)).1 (by_contra fun n => h ((Iwasawa.isUnit_iff r).2 ((TruncatedWittQuotient.isThick p j κ).isUnit (Ne.isUnit n))))
  have : RingHom.ker (aug (TruncatedWittQuotient p j κ) Γ) ≤ I.radical := by
    rw [ker_aug, augIdeal_le]
    intro t _
    obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_mem (G.U c)
    obtain ⟨s, k⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (of (TruncatedWittQuotient p j κ) t - 1) 1 n
    have z : of _ (t ^ p ^ n) - 1 ∈ I := by
      rw [RingHom.sub_mem_ker_iff, map_one]
      exact LinearMap.ext fun f => funext fun x => by rw [G.act_of, show G.q c _ = 1 from hn t, one_mul]; rfl
    refine Ideal.mem_radical_of_pow_mem (m := p ^ n) ?_
    convert sub_mem (I.le_radical z) (I.radical.mul_mem_right ((of _ t - 1) * s) hp) using 1
    rw [map_pow]; rw [sub_add_cancel] at k; linear_combination -k
  refine (Submodule.sub_mem_iff_left _ (y := algebraMap _ _ (aug _ _ r)) ?_).1 (this (by simp))
  rw [e, map_mul, map_natCast]; exact Ideal.mul_mem_right _ _ hp

variable [Algebra (ZMod p) κ] [CommRing O] [IsCoef p O] [CommRing R] [CA.IsCNL R] [StableData p] [Stable p] [Pat.ChainData p] {A A' B : ι → Type}
  [∀ i, CommRing (A i)] [∀ i, CommRing (A' i)] [∀ i, CommGroup (B i)] [∀ i, Algebra (ZMod p) (A i)] [∀ i, Algebra (ZMod (p ^ j)) (A' i)]
  {β : ∀ i, B i →* A i} {β' : ∀ i, B i →* A' i} {π : ∀ i, A' i →+* A i} {ξ : (∀ i, A i) →+* κ} {ξ' : (∀ i, A' i) →+* TruncatedWittQuotient p j κ}
  {Y : OperatorCalculus.Cx (Iwasawa O Γ)} {Z : α → End Y} {v : J ⥤ K} {x : ∀ i, Pt O Γ (A' i)} {L : ∀ i, Pat.Layer p (β i) K α}

set_option maxHeartbeats 1000000 in
theorem second (M : ∀ i, Model j G Z v (π i) (β' i) (x i) (L i)) (th : ∀ i, IsThick p j (π i) (β' i) (β i))
    (red : ∀ a, TruncatedWittQuotient.red p j κ (ξ' a) = ξ fun i => π i (a i))
    (mon : ∀ (b : ∀ i, B i) (c : κˣ), ξ (fun i => β i (b i)) = c → ξ' (fun i => β' i (b i)) = TruncatedWittQuotient.teich p j κ c) (z : ℕ → List α) (σ : ι → ℕ)
    {T : (ℕ → Iwasawa O Γ) →+* R} {e : ℕ → End Y} (he : ∀ a, e a = ((z a).map Z).prod) (m : OperatorCalculus.Summand T (OperatorCalculus.seq e))
    (riesz : OperatorCalculus.Riesz ((residue R).comp T) (OperatorCalculus.seq e)) (np : ∀ n > 0, Subsingleton (m.P.X n)) (g : R →+* Iwasawa (TruncatedWittQuotient p j κ) Γ) [IsLocalHom g]
    (chr : ∀ t, g (T fun _ => of O t) = (ξ' fun i => x i (of O t)) • of (TruncatedWittQuotient p j κ) t)
    (res : ∀ a, TruncatedWittQuotient.red p j κ (aug _ _ (g (T a))) = ξ fun i => π i (x i (a (σ i)))) :
    (∀ c, Pat.Fitting (Pat.patchedOperator₂ ξ L (z ∘ σ) (v.obj c))) ∧ ∃ E : LinearComplexDiagram (TruncatedWittQuotient p j κ) J, Nonempty (Tens G (.id _) ((OperatorCalculus.tens g).cx.obj m.P) E) ∧
      Nonempty (Pat.Shows ξ L (z ∘ σ) v (E.cx (p ^ j) (TruncatedWittQuotient.teich p j κ))) := by
  have := TruncatedWittQuotient.isCNL_iwasawa_wittQuotient p j Γ κ
  have := fun i => pComplete p (A i)
  have : ∀ i, PComplete p (A' i) := fun _ => .of_isNilpotent ⟨j, p_pow ..⟩
  obtain ⟨x', hx⟩ := exists_piMeas p Γ ξ'
  obtain ⟨Li, hL⟩ := OperatorCalculus.Lift.exists_pi (Y := fun _ : ℕ => Y) σ fun i => (OperatorCalculus.tens (x i).taylor).lift Y
  have ax (μ) : aug _ _ (x' μ) = ξ' fun i => aug _ _ (μ i) := by
    have au {A : Type} [CommRing A] [PComplete p A] (μ) := apply_eq_sum (aug A Γ).toRingHom (U := ⊤) (by simp) μ
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, aug_of, mul_one, Algebra.algebraMap_self_apply] at au
    simp only [au, hx, ← map_sum, Finset.sum_fn]
  have ex := exists_proj (x' := x') m riesz Li g (by
    refine seq_ext p j (fun t => .trans (Iwasawa.ext fun U => ?_) (chr t).symm) fun a => .trans ?_ (res a).symm
    · ext k
      by_cases c : (t : Γ ⧸ U.toSubgroup) = k <;> simp [hx, Pt.taylor_of, Pt.coe_chr, ← Algebra.smul_def, c, ← Pi.zero_def]
    simp [ax, red])
  choose s' hs' using fun i => (M i).up.base (x i).taylor (.id _) rfl
  choose s hs using fun i => (M i).dn.base (x i).taylor (mapCoeff Γ (π i)) (Pt.taylor_map ..)
  choose w cg hw using fun i => (M i).exists_op (hs i) (z (σ i))
  obtain ⟨η, loc⟩ := ex (OperatorCalculus.piEnd _ w) (by
    obtain ⟨S, -, gen⟩ := IsFiniteZpModule.exists_finset (.univ : Set Γ)
    let u (t : Option S) : ∀ i, Iwasawa (A' i) Γ := t.elim p fun t _ => of _ t.1 - 1
    rw [OperatorCalculus.seq, hL, ← map_sub]
    refine null_pi ((residue _).comp x') u
      (fun t => (residue_eq_zero_iff (x' (u t))).2 fun k => ((k.map (aug _ _)).map (TruncatedWittQuotient.red p j κ)).ne_zero ?_) _ fun i => ?_
    · cases t
      · simp only [u, Option.elim, map_natCast, CharP.cast_eq_zero]
      · simp [u, ax, ← Pi.zero_def]
    rw [Pi.sub_apply, OperatorCalculus.Coeff.lift_map, he]
    refine Submodule.smul_mono_left (fun μ m => ?_) (cg i)
    obtain ⟨a, (k : aug _ _ μ = _)⟩ := ((th i).ker _).1 m
    have le : RingHom.ker (aug (A' i) Γ) ≤ Ideal.span (Set.range (u · i)) := ker_aug.le.trans ((Ideal.span_mono (Set.image_mono gen)).trans
      ((augIdeal_topologicalClosure (A := A' i) _).le.trans (augIdeal_le.2 fun t m => Ideal.subset_span ⟨some ⟨t, m⟩, rfl⟩)))
    have hp : (p : Iwasawa (A' i) Γ) ∈ Ideal.span (Set.range (u · i)) := Ideal.subset_span ⟨none, rfl⟩
    refine (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right (algebraMap (A' i) (Iwasawa (A' i) Γ) a) _ hp)).1 (le ?_)
    simp [k])
  clear ex
  choose I₁ I₂ _ _ fp using G.exists_fp
  obtain ⟨t', h'⟩ := exists_patched_tensor ξ' (fun i => (OperatorCalculus.tens (x i).taylor).cx.obj Y) x' (.id _) (σ := fun i => i) Function.injective_id (fun i => (s' i).near)
    (fun c => ⟨I₁ c, I₂ c, inferInstance, inferInstance, .univ, fun _ _ e => congrArg ξ' (funext (e · trivial)), fun i _ => ⟨Function.bijective_id, by
      have := fp c (.id (A' i)) 0 Function.surjective_id (by simp)
      rwa [show mapCoeff Γ (.id (A' i)) = .id _ from RingHom.ext fun _ => Iwasawa.ext fun _ => by ext; simp] at this⟩⟩)
    fun c r v q => by simp only [RingHom.comp_apply, RingHom.id_apply, G.act_apply, hx, ← map_mul, ← map_sum, Finset.sum_fn]; rfl
  obtain ⟨t, h⟩ := exists_patched_tensor ξ (fun i => (OperatorCalculus.tens (x i).taylor).cx.obj Y) x' (mapCoeff Γ (TruncatedWittQuotient.red p j κ)) (σ := fun i => i) Function.injective_id
    (fun i => (s i).near) (fun c => ⟨I₁ c, I₂ c, inferInstance, inferInstance, .univ, fun _ _ e => congrArg ξ (funext (e · trivial)),
      fun i _ => ⟨Function.bijective_id, fp c _ _ (th i).surj (th i).ker⟩⟩)
    fun c r v q => by simp only [RingHom.comp_apply, G.act_apply, coeff_proj_mapCoeff, hx, red, ← map_mul, ← map_sum, Finset.sum_fn]; rfl
  have nq (n) (k : n > 0) : Subsingleton (((OperatorCalculus.tens g).cx.obj m.P).X n) :=
    ModuleCat.subsingleton_of_isZero ((OperatorCalculus.tens g).F.map_isZero (have := np n k; ModuleCat.isZero_of_subsingleton _))
  obtain ⟨E, ⟨u'⟩⟩ := exists_tens G (.id _) ((OperatorCalculus.tens g).cx.obj m.P) nq
  obtain ⟨N, ⟨u⟩⟩ := exists_tens G (mapCoeff Γ (TruncatedWittQuotient.red p j κ)) ((OperatorCalculus.tens g).cx.obj m.P) nq
  obtain ⟨F', hom', nat', e'⟩ := t'.exists_map u' η
  obtain ⟨F, hom, nat, eF⟩ := t.exists_map u η
  choose ρ _ hρ using u'.exists_red u (π := TruncatedWittQuotient.red p j κ) rfl
  have key (c) : Pat.Fitting (Pat.patchedOperator₂ ξ L (z ∘ σ) (v.obj c)) ∧ Pat.Localises (Pat.patchedOperator₂ ξ L (z ∘ σ) (v.obj c)) (F c) := by
    refine loc (fun r m => (act_nil (G := G) c m).imp fun n k => ?_) (t.is c) (u.is c) _ _ ?_ (eF c)
    · refine LinearMap.ext ((TruncatedWittQuotient.isThick p j κ).surj.comp_left.forall.2 fun f => ?_)
      rw [← map_pow, RingHom.comp_apply, ← G.act_coeff, map_pow, k]; exact funext fun _ => map_zero _
    have := h.op c (fun i => (L i).word (z (σ i)) (v.obj c)) (fun _ : Unit => 1) fun _ => w
    simp only [Fintype.sum_unique, map_one, Pi.one_apply, one_smul] at this
    exact this (hw · c)
  refine ⟨fun c => (key c).1, E, ⟨u'⟩, ⟨_, _, fun i => (M i).integral, _, isUltraMap (TruncatedWittQuotient.isThick p j κ) red mon F' hom' nat', N.cx p (Units.coeHom κ),
    scalar_linearComplexDiagram _ _, _, isRed_of_flat (TruncatedWittQuotient.isThick p j κ) (fun c => (ρ c).toAddMonoidHom) (fun n => ?_) u' u hρ, _, isMap_lin _ F hom nat,
    fun c n y m => ?_, fun c => (key c.1).2⟩⟩
  · let _ := g.toAlgebra
    exact inferInstanceAs (Module.Flat (Iwasawa (TruncatedWittQuotient p j κ) Γ) (TensorProduct R (Iwasawa (TruncatedWittQuotient p j κ) Γ) (m.P.X n)))
  obtain ⟨r, hr, k⟩ := h'.red h rfl red c (fun i => (M i).r c) fun i n y f =>
    tens_ind (fun r y => by dsimp only; rw [hs, hs', (M i).r_b, G.act_coeff]; rfl) (fun _ _ a b => by simp only [map_add, LinearMap.add_apply, a, b]) y
  exact ((t'.is c).ind (P := fun a => ρ c (F' c a) = F c (r a)) (fun _ _ _ => by rw [e', hρ, hr, eF])
    (fun _ _ a b => by simp only [map_add, a, b]) _).trans (congrArg (F c) (k n y m))

end ArtinAllFields.SphereSpectrum.Lim
