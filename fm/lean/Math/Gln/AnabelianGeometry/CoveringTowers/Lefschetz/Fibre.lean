import Gln.AnabelianGeometry.CoveringTowers.Crowell.Fibre
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Characters
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Equivariant
import Gln.AnabelianGeometry.CoveringTowers.Surface.AlexanderMap
import Gln.AnabelianGeometry.CoveringTowers.Traces.Stabilizer

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Function Matrix

variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] {W N : Subgroup E}

namespace Lefschetz

theorem eigenspaceTrace_eq_matrix_trace [N.Normal] [IsTopologicallyFG N]
    (hW : IsClosed (W : Set E)) (hN : IsOpenIn N W) {χ : W →* PadicAlgCl p} (hχ : χ ≠ 1)
    (hNχ : N ≤ χ.ker.map W.subtype) (hWχ : derived W 1 ≤ χ.ker.map W.subtype) {ι : Type} [Fintype ι]
    {Φ : E → ι → PadicAlgCl p} (hΦ : IsEquivariant χ (derived W 1) Φ)
    (hfree : ∀ a, (∀ x ∈ derived W 1, a ⬝ᵥ Φ x = 0) → a = 0)
    (hspan : ∀ f, IsEquivariant χ (derived W 1) f → ∃ a, ∀ x ∈ derived W 1, a ⬝ᵥ Φ x = f x)
    {e : E} (he : e ∈ characterStabilizer χ) {B : Matrix ι ι (PadicAlgCl p)}
    (hB : ∀ x ∈ derived W 1, Φ (e * x * e⁻¹) = B *ᵥ Φ x) :
    eigenspaceTrace (homologyTrace p N) N χ e = B.trace := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, χ t ≠ 1 := DFunLike.ne_iff.1 hχ
  obtain ⟨c, hc, hcΦ⟩ := hΦ.exists_extension_of_derived hχ
  have hle := Subgroup.map_subtype_le χ.ker
  have hm := mt (Subgroup.relIndex_eq_zero_of_le_right hle) (hN.relIndex_ne_zero hW)
  have hcN := hc.mono hNχ
  have hmem (w : W) (n : N) := commutator_mem_derived w.2 (hN.le n.2)
  have hconj (e : E) (n : N) := ‹N.Normal›.conj_mem _ n.2 e
  have key (w : W) (n : N) : (χ w - 1) • c n = Φ (w * n * (w : E)⁻¹ * (n : E)⁻¹) := by
    rw [← hcΦ _ (hmem w n), hcN.map_commutator w n.2 (hconj w n)]
  let j : (ι → PadicAlgCl p) →ₗ[PadicAlgCl p] firstCohomology p N :=
    { toFun a := ⟨fun n => a ⬝ᵥ c n, continuous_const.dotProduct hcN.continuousOn.domRestrict,
        fun x y => by simp [hcN.map_mul _ x.2 _ y.2]⟩
      map_add' _ _ := Subtype.ext (funext fun _ => add_dotProduct ..)
      map_smul' _ _ := Subtype.ext (funext fun _ => smul_dotProduct ..) }
  rw [← B.trace_transpose, ← Matrix.trace_toLin'_eq]
  refine eigenspaceTrace_homologyTrace (hN.relIndex_ne_zero hW)
    (fun w hw => (Subgroup.mem_map_iff_mem W.subtype_injective).1 (hNχ hw)) j
    ((injective_iff_map_eq_zero _).2 fun a ha => hfree a fun x hx => ?_) (fun f => ⟨?_, fun hf => ?_⟩) _
    fun a => Subtype.ext (funext fun n => ?_)
  · have : a ⬝ᵥ c (x ^ _) = 0 := congr(($ha).1 ⟨_, N.pow_relIndex_mem (hWχ hx)⟩)
    rwa [hc.map_pow (hWχ hx), hcΦ x hx, dotProduct_smul,
      smul_eq_zero_iff_right (Nat.cast_ne_zero.2 hm)] at this
  · rintro ⟨a, rfl⟩ w
    exact Subtype.ext (funext fun n =>
      (congrArg (a ⬝ᵥ ·) (hcN.map_conj w n n.2)).trans (dotProduct_smul ..))
  · obtain ⟨F, hF, hFf⟩ := exists_isEquivariant_of_eigenvector (hN.of_le hNχ hle) hm hf
    obtain ⟨a, ha⟩ := hspan F (hF.mono hWχ)
    refine ⟨a, Subtype.ext (funext fun n => smul_right_injective _ (sub_ne_zero.2 ht) ?_)⟩
    change (χ t - 1) • (a ⬝ᵥ c n) = (χ t - 1) • f.1 n
    rw [← dotProduct_smul, key, ha _ (hmem t n), (hF.mono hNχ).map_commutator t n.2 (hconj t n), hFf]
  · obtain ⟨he, heχ⟩ := mem_characterStabilizer_iff.1 he
    have : (χ t - 1) • c (e * n * e⁻¹) = (χ t - 1) • B *ᵥ c n := by
      rw [← mulVec_smul, key t n, ← hB _ (hmem t n), ← heχ t, key _ ⟨_, hconj e n⟩]
      simp [mul_assoc]
    change a ⬝ᵥ c (e * n * e⁻¹) = (Bᵀ *ᵥ a) ⬝ᵥ c n
    rw [smul_right_injective _ (sub_ne_zero.2 ht) this, dotProduct_mulVec, mulVec_transpose]

end Lefschetz

namespace Crowell.IsAlexanderMap

open Lefschetz

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  {K : Crowell p T} {τ : W →ₜ* T} {q : derived W 1 →ₜ* Multiplicative K.module}
  (h : K.IsAlexanderMap τ q) {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T))
include h

theorem exists_linearForm {f : E → PadicAlgCl p}
    (hf : IsEquivariant (χ.comp τ.toMonoidHom) (derived W 1) f) :
    ∃ l : K.module →ₛₗ[(Iwasawa.eval p χ hχ).toRingHom] PadicAlgCl p, ∀ x, l (q x).toAdd = f x := by
  have := Profinite.compactSpace_of_isClosed (isClosed_derived_succ W 0)
  have : T2Space (Multiplicative K.module) := inferInstanceAs (T2Space K.module)
  let f' : derived W 1 →ₜ* Multiplicative (PadicAlgCl p) :=
    ⟨.mk' (fun x => .ofAdd (f x)) fun x y => hf.map_mul _ x.2 _ y.2, hf.continuousOn.domRestrict⟩
  obtain ⟨l, hl, hlf⟩ : ∃ l : K.module →+ PadicAlgCl p, Continuous l ∧ ∀ x, l (q x).toAdd = f x :=
    have hker x (hx : q x = 1) := Layer.apply_eq_one f' ((h.eq_one_iff x).1 hx)
    let l := Profinite.descend q h.surjective f' hker
    ⟨AddMonoidHom.toMultiplicative.symm l.toMonoidHom, l.continuous,
      Profinite.descend_apply q h.surjective f' hker⟩
  refine ⟨⟨l.toAddHom, fun a v => ?_⟩, hlf⟩
  change l (a • v) = Iwasawa.eval p χ hχ a * l v
  induction a using Iwasawa.induction_on with
  | closed => exact isClosed_eq (by fun_prop) ((Iwasawa.continuous_eval_character hχ).mul continuous_const)
  | of t =>
    obtain ⟨w, rfl⟩ := h.scalar_surjective t
    obtain ⟨x, rfl⟩ : ∃ x, (q x).toAdd = v := h.surjective (.ofAdd v)
    rw [← h.conj w x ⟨_, conj_mem_derived (fun y hy => (w * ⟨y, hy⟩ * w⁻¹).2) x.2⟩ rfl, hlf, hlf,
      Iwasawa.eval_of]
    exact hf.map_conj w x x.2
  | add a b ha hb => simp only [add_smul, map_add, ha, hb, add_mul]

theorem hasFibreTrace [N.Normal] [IsTopologicallyFG N]
    (hW : IsClosed (W : Set E)) (hN : IsOpenIn N W) (hne : χ ≠ 1)
    (hNχ : N ≤ (χ.comp τ.toMonoidHom).ker.map W.subtype) {e : E}
    (he : e ∈ characterStabilizer (χ.comp τ.toMonoidHom)) {α : T →ₜ* T} (hα : ∀ t, χ (α t) = χ t)
    {f : K.module → K.module} (hf : IsSemilinear α f)
    (hfe : ∀ x x', x'.1 = e * x.1 * e⁻¹ → (q x').toAdd = f (q x).toAdd) :
    K.HasFibreTrace f χ hχ (eigenspaceTrace (homologyTrace p N) N (χ.comp τ.toMonoidHom) e) := by
  obtain ⟨F⟩ := K.nonempty_fibre_eval hχ hne
  obtain ⟨B, hB⟩ := F.exists_matrix F hf (Iwasawa.eval_map_of_eq hχ hχ hα)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : E → Fin (K.rank - 2) → PadicAlgCl p, ∀ x, Φ x.1 = F.map (q x).toAdd :=
    ⟨_, Subtype.val_injective.extend_apply (fun x => F.map (q x).toAdd) 0⟩
  have hconj {e x : E} (he : e ∈ Subgroup.normalizer (W : Set E)) (hx : x ∈ derived W 1) :
      e * x * e⁻¹ ∈ derived W 1 := conj_mem_derived (fun y => (he y).1) hx
  refine F.hasFibreTrace_iff.2 ⟨B, hB, (eigenspaceTrace_eq_matrix_trace (Φ := Φ) hW hN
    (fun h₁ => hne ((MonoidHom.cancel_right h.scalar_surjective).1 h₁)) hNχ (fun x hx => ?_)
    ⟨?_, fun x hx y hy => ?_, fun w x hx => ?_⟩ (fun a ha => ?_) (fun c hc => ?_) he fun x hx => ?_).symm⟩
  · exact ⟨⟨x, derived_le hW 1 hx⟩, (congrArg χ ((h.scalar_eq_one_iff _).2 hx)).trans χ.map_one, rfl⟩
  · exact continuousOn_iff_continuous_domRestrict.2 <|
      ((IsModuleTopology.continuous_of_linearMapₛₗ (Iwasawa.continuous_eval_character hχ) F.map).comp
        (continuous_toAdd.comp q.continuous)).congr fun x => (hΦ x).symm
  · rw [hΦ ⟨x, hx⟩, hΦ ⟨y, hy⟩, ← map_add, ← toAdd_mul, ← map_mul, ← hΦ]
    rfl
  · rw [hΦ ⟨_, hconj (Subgroup.le_normalizer w.2) hx⟩, h.conj w ⟨x, hx⟩ _ rfl, map_smulₛₗ, ← hΦ]
    exact congrArg (· • Φ x) (Iwasawa.eval_of χ hχ _)
  · refine congrFun (F.matrix_ext (B := replicateRow Unit a) (B' := 0) fun v => ?_) ()
    obtain ⟨x, rfl⟩ : ∃ x, (q x).toAdd = v := h.surjective (.ofAdd v)
    rw [zero_mulVec, ← hΦ]
    exact funext fun _ => ha x x.2
  · obtain ⟨l, hl⟩ := h.exists_linearForm hχ hc
    obtain ⟨l', hl'⟩ := F.exists_lift l
    obtain ⟨a, rfl⟩ := (dotProductEquiv _ _).surjective l'
    exact ⟨a, fun x hx => by rw [hΦ ⟨x, hx⟩, ← hl ⟨x, hx⟩, hl']; rfl⟩
  · rw [hΦ ⟨_, hconj (characterStabilizer_le_normalizer _ he) hx⟩, hfe ⟨x, hx⟩ _ rfl, hB, ← hΦ]

end Crowell.IsAlexanderMap

end MainClauses.AnabelianReciprocity.Tower
