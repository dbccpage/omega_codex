import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Tori.PrimeConditions
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.TorusCoordinates
namespace ArtinSoluble.D
open Lines Filter
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {g : 𝔾 p} {S T Q Z : Set (Place p)} {P P' : K.toSubgroup → Prop}
  {l : K.toSubgroup → ℤ_[p]} {q : Marked p} {J : Finset (Marked p)} {w : Place p}

def IsConj.Anti (c : IsConj K g) (l : K.toSubgroup → ℤ_[p]) : Prop := ∀ x, l (c.θ x) = -l x

variable (K g) in
structure AuxSet (P : K.toSubgroup → Prop) (T Q : Set (Place p)) : Prop where
  primeSet : IsPrimeSet K Q
  conj : ∀ w, g • w ∈ Q ↔ w ∈ Q
  avoid : ∀ w ∈ Q, ∀ x : 𝔾 p, x • w ∉ T
  deep : ∀ w ∈ Q, w.IsDeep K
  degree : ∀ w ∈ Q, w.D ≤ K
  frob : ∀ w ∈ Q, ∀ φ : K.toSubgroup, w.IsFrob K φ → P φ
  onto : ∃ T', IsLevel ⊤ T' ∧ T ⊆ T' ∧ Aux.Onto K ℤ_[p] T' Q
  uniform : ∀ q : Marked p, q.IsDeep K → q.w ∉ Q → ∃ l ∈ Homs K (Q ∪ q.w.prime K), l (inK _ q.τ) = 1

theorem exists_auxSet (hp : p ≠ 2) (hK : TotallyComplex K.toSubgroup) (c : IsConj K g) (hP : Thick K P) (hT : IsPrimeSet K T) :
    ∃ Q, AuxSet K g P T Q := by
  have h := hP.and (hP.θ c)
  obtain ⟨S, hS, hlev⟩ := h.level
  obtain ⟨T', hT', hsub⟩ : ∃ T', IsLevel ⊤ T' ∧ T ∪ S ⊆ T' :=
    ⟨_, (isLevel_pPlaces ⊤).union (isPrimeSet_primesOf ⊤ (hT.union hS).finite), fun w hw => .inr ⟨w, hw, 1, trivial, one_smul _ _⟩⟩
  obtain ⟨Q₁, a₁, d₁, h₁⟩ := Aux.exists_onto hp hK (hT'.mono le_top) h.rich_of_thick
  obtain ⟨Q₂, a₂, d₂, h₂⟩ := Aux.exists_uniform hp hK (hT'.mono le_top) h.rich_of_thick
  let Ok (w : Place p) := w.IsDeep K ∧ w.D ≤ K ∧ ∀ φ : K.toSubgroup, w.IsFrob K φ → P φ ∧ P (c.θ φ)
  have hOk {x : 𝔾 p} (hx : ∀ y, x * y * x⁻¹ ∈ K ↔ y ∈ K)
      (hP : ∀ a b : K.toSubgroup, b.1 = x * a * x⁻¹ → P a ∧ P (c.θ a) → P b ∧ P (c.θ b)) {w} (h : Ok w) : Ok (x • w) := by
    have hx' y : x⁻¹ * y * x⁻¹⁻¹ ∈ K ↔ y ∈ K := by rw [← hx]; simp [mul_assoc]
    refine ⟨h.1.conj hx, fun y hy => (hx' y).1 (by simpa using h.2.1 (Place.mem_D_smul.1 hy)), fun φ hφ => ?_⟩
    have := hφ.conj (L := K.toSubgroup) hx'
    rw [inv_smul_smul] at this
    exact hP ⟨_, this.mem⟩ φ (by simp [mul_assoc]) (h.2.2 _ this)
  let Q := {w : Place p | w.char ∈ Place.char '' (Q₁ ∪ Q₂) ∧ Ok w}
  have hQ : IsPrimeSet K Q := ⟨fun k hk w hw => ⟨(Place.char_smul k w).symm ▸ hw.1,
    hOk (fun y => (K.toSubgroup.mul_mem_cancel_right (inv_mem hk)).trans (K.toSubgroup.mul_mem_cancel_left hk))
      (fun a b e => (Subtype.ext e : b = ⟨k, hk⟩ * a * (⟨k, hk⟩ : K.toSubgroup)⁻¹) ▸ h.conj _ a) hw.2⟩,
    (a₁.primeSet.union a₂.primeSet).finite.subset (Set.image_subset_iff.2 fun _ h => h.1)⟩
  have hc {w} (hw : w ∈ Q) : g • w ∈ Q := ⟨(Place.char_smul g w).symm ▸ hw.1, hOk c.conj (fun a b e ha => by
    obtain rfl : b = c.θ a := Subtype.ext e
    refine ⟨ha.2, ?_⟩
    convert hP.conj c.φ a ha.1 using 1; ext; simp [mul_assoc]) hw.2⟩
  have hle {Q'} (a : Aux.IsAux K T' {x | ∃ hx : x ∈ K, P ⟨x, hx⟩ ∧ P (c.θ ⟨x, hx⟩)} Q') (d : ∀ w ∈ Q', w.IsDeep K)
      (s : Q' ⊆ Q₁ ∪ Q₂) : Q' ⊆ Q := fun w hw => by
    refine ⟨⟨w, s hw, rfl⟩, d w hw, fun y hy => ?_, fun φ hφ => ?_⟩
    · obtain ⟨q, -, ⟨k, hk, rfl⟩, -, hD, -⟩ := a.frob w hw
      exact (mul_mem_cancel_left (inv_mem hk)).1 ((mul_mem_cancel_right hk).1 (hD (Place.mem_D_smul.1 hy)))
    · obtain ⟨x, ⟨hx, e⟩, -, k, hk, hr⟩ := a.frob_conj hw hφ
      have := hlev _ ((⟨k, hk⟩ * ⟨x, hx⟩ * (⟨k, hk⟩ : K.toSubgroup)⁻¹)⁻¹ * φ)
        (ramKer_mono le_rfl (Set.subset_union_right.trans hsub) hr) (h.conj ⟨k, hk⟩ _ e)
      rwa [mul_inv_cancel_left] at this
  have s₂ := hle a₂ d₂ Set.subset_union_right
  refine ⟨Q, hQ, fun w => ⟨fun h => (hQ.stable.smul_mem_iff c.sq).1 (by rw [mul_smul]; exact hc h), hc⟩, ?_, fun _ h => h.2.1,
    fun _ h => h.2.2.1, fun _ h φ hφ => (h.2.2.2 φ hφ).1,
    ⟨T', hT', Set.subset_union_left.trans hsub, h₁.mono (hle a₁ d₁ Set.subset_union_left)⟩, fun q hq hn => ?_⟩
  · rintro w ⟨⟨v, hv, e⟩, -⟩ x hx
    obtain ⟨y, rfl⟩ := Place.char_eq_iff.1 e
    rw [← mul_smul] at hx
    exact hv.elim (a₁.avoid v · _ (hsub (.inl hx))) (a₂.avoid v · _ (hsub (.inl hx)))
  · obtain ⟨F, hF⟩ := h₂ q hq fun h => hn (s₂ h)
    refine ⟨fun x => (F (toCl _ _ x)).toAdd, Homs.mono (Set.union_subset_union_left _ s₂)
      ⟨by simp, F.continuous.comp (toCl _ _).continuous, fun w hw x hx => ?_⟩, ?_⟩ <;> dsimp only
    · rw [← cl_coe, cl_eq_one_of_mem_I hw hx]; simp
    · rw [← cl_coe, inK_of_mem hq.isTau.1.2, hF]; rfl

namespace Tori
theorem conj_iff (c : IsConj K g) (hZ : IsStable K Z) (h : ∀ w ∈ Z, g • w ∈ Z) (w) : g • w ∈ Z ↔ w ∈ Z :=
  ⟨fun e => (hZ.smul_mem_iff c.sq).1 (by rw [mul_smul]; exact h _ e), h w⟩

theorem comp_θ (c : IsConj K g) (h : l ∈ Homs K S) (hS : ∀ w, g • w ∈ S → w ∈ S) : l ∘ c.θ ∈ Homs K S :=
  ⟨fun a b => by simp [h.1], h.2.1.comp (Continuous.subtype_mk (f := fun x : K.toSubgroup => g * x * g⁻¹) (by fun_prop) _),
    fun w hw x hx => h.2.2 (g • w) (mt (hS w) hw) _ (Place.conj_mem_I_smul.2 hx)⟩

theorem tame_θ (c : IsConj K g) (h : l ∈ Tame K S) (hS : ∀ w, g • w ∈ S → w ∈ S) : l ∘ c.θ ∈ Tame K S :=
  ⟨comp_θ c h.1 hS, fun w hw x hx => h.2 (g • w) (by simpa) _ (Place.conj_mem_D_smul.2 hx)⟩

theorem anti_sub (c : IsConj K g) (h : l ∈ Homs K S) : c.Anti (l - l ∘ c.θ) := fun x => by
  have : c.θ (c.θ x) = c.φ * x * c.φ⁻¹ := by ext; simp [mul_assoc]
  simp [this, Homs.conj h]

theorem zero_smul_D (h : l ∈ Homs K S) {v : Place p} (hw : w ∈ v.prime K) (h0 : ∀ x : K.toSubgroup, ↑x ∈ v.D → l x = 0)
    (x : K.toSubgroup) (hx : ↑x ∈ w.D) : l x = 0 := by
  obtain ⟨k, hk, rfl⟩ := hw
  rw [← Homs.conj h (⟨k, hk⟩ : K.toSubgroup)⁻¹]
  exact h0 _ (by simpa using Place.mem_D_smul.1 hx)

theorem unram_of_τ (h : l ∈ Homs K S) (hq : q.IsDeep K) (h0 : l (inK _ q.τ) = 0) (hw : w ∈ q.w.prime K)
    (x : K.toSubgroup) (hx : ↑x ∈ w.I) : l x = 0 := by
  let F : K.toSubgroup →ₜ* Multiplicative ℤ_[p] := ⟨.mk' (fun x => .ofAdd (l x)) h.1, h.2.1⟩
  rw [inK_of_mem hq.isTau.1.2] at h0
  exact Aux.unram_of_mem_prime F hw (fun x hx => (Subgroup.mem_map_iff_mem (K := F.toMonoidHom.ker) K.toSubgroup.subtype_injective).1
    (hq.isTau.I_le hq.moving (isClosed_map_subtype (H := F.toMonoidHom.ker) (show IsClosed {x | l x = 0} from isClosed_eq h.2.1 continuous_const))
      ⟨_, h0, rfl⟩ ⟨hx, x.2⟩)) x hx

theorem exists_local (hq : q.IsDeep K) (a b : ℤ_[p]) : ∃ f : ↥(q.w.D ⊓ K) →ₜ* Multiplicative ℤ_[p],
    ∀ l : K.toSubgroup → ℤ_[p], (∀ (x : K.toSubgroup) (hx : ↑x ∈ q.w.D), l x = (f ⟨x, hx, x.2⟩).toAdd) →
      l (inK _ q.τ) = a ∧ l (inK _ q.φ) = b := by
  obtain ⟨f, h1, h2, -⟩ := hq.exists_coords
  have hc : Continuous fun x => (f x).toAdd := f.continuous
  refine ⟨⟨.mk' (fun x => .ofAdd (a * (f x).toAdd.1 + b * (f x).toAdd.2)) fun x y => ?_,
    (continuous_const.mul hc.fst).add (continuous_const.mul hc.snd)⟩, fun l h => ?_⟩
  · rw [← ofAdd_add, map_mul f]; congr 1; simp; ring
  · rw [inK_of_mem hq.isTau.1.2, inK_of_mem hq.isFrob.1]
    replace h (x : K.toSubgroup) hx : l x = a * (f ⟨x, hx, x.2⟩).toAdd.1 + b * (f ⟨x, hx, x.2⟩).toAdd.2 := h x hx
    rw [h ⟨q.τ, _⟩ (q.w.I_le_D hq.isTau.1.1), h1 _ rfl, h ⟨q.φ, _⟩ hq.isFrob.mem_D, h2 _ rfl]; simp
end Tori
open Tori

theorem IsConj.Anti.bar {c : IsConj K g} (h : c.Anti l) (hl : l ∈ Homs K S) (hq : q.IsDeep K) :
    l (inK _ (bar g q).τ) = l (inK _ q.τ) ∧ l (inK _ (bar g q).φ) = -l (inK _ q.φ) := by
  rw [inK_of_mem hq.isTau.1.2, inK_of_mem hq.isFrob.1, ← h, ← neg_neg (l ⟨q.τ, _⟩), ← Homs.inv hl, ← h]
  exact ⟨congrArg l (inK_coe _ (c.θ (⟨q.τ, hq.isTau.1.2⟩ : K.toSubgroup)⁻¹)), congrArg l (inK_coe _ (c.θ ⟨q.φ, hq.isFrob.1⟩))⟩

theorem IsConj.Anti.of_conj {c : IsConj K g} (h : c.Anti l) (hl : l ∈ Homs K S) {y : 𝔾 p} (hy : y * g⁻¹ ∈ K) {a b : K.toSubgroup}
    (e : b.1 = y * a * y⁻¹) : l b = -l a := by
  rw [← h, ← Homs.conj hl ⟨_, hy⟩ (c.θ a)]; congr 1; ext; simp [e, mul_assoc]

theorem IsConj.Anti.sq {c : IsConj K g} (h : c.Anti l) (hl : l ∈ Homs K S) {y : 𝔾 p} (hy : y * g⁻¹ ∈ K) {a : K.toSubgroup}
    (e : a.1 = y * y) : l a = 0 := self_eq_neg.1 (h.of_conj hl hy (by rw [e]; group))

namespace AuxSet
variable (h : AuxSet K g P T Q) {ι : Type}
include h

theorem anti (hS : S ⊆ T) (hP : ∀ x, P x → P' x) : AuxSet K g P' S Q :=
  { h with avoid := fun w hw x e => h.avoid w hw x (hS e), frob := fun w hw φ e => hP _ (h.frob w hw φ e)
           onto := h.onto.imp fun _ a => ⟨a.1, hS.trans a.2.1, a.2.2⟩ }

theorem not_mem (hw : w ∈ T) : w ∉ Q := fun e => h.avoid w e 1 (by simpa)

theorem new (hJ : New K S J) (hT : ∀ q ∈ J, q.w ∈ T) : New K (S ∪ Q) J :=
  { hJ with not_mem := fun q hq e => e.elim (hJ.not_mem q hq) (h.not_mem (hT q hq)) }

theorem saturate : ∃ T', IsLevel ⊤ T' ∧ T ⊆ T' ∧ AuxSet K g P T' Q := by
  obtain ⟨T', h1, h2, h3⟩ := h.onto
  refine ⟨_, (isLevel_pPlaces ⊤).union (isPrimeSet_primesOf ⊤ (h1.finite.subset (Set.image_mono h2))),
    fun w hw => .inr ⟨w, hw, 1, trivial, one_smul _ _⟩, { h with avoid := ?_, onto := ⟨T', h1, ?_, h3⟩ }⟩
  · rintro w hw x (e | ⟨v, hv, y, -, e⟩)
    · exact (h.deep w hw).1.not_mem_pPlaces (by simpa using e)
    · exact h.avoid w hw (y⁻¹ * x) (by simpa [mul_smul, ← e])
  · rintro w (e | ⟨v, hv, y, hy, rfl⟩)
    exacts [h1.pPlaces_subset e, h1.stable y hy v (h2 hv)]

theorem exists_hom (v : ι → Place p) (hT : ∀ i, v i ∈ T ∪ pPlaces p) (hinj : ∀ i j, ∀ k ∈ K, k • v i = v j → i = j)
    (hZ : ∀ i, (v i).prime K ⊆ Z) (f : ∀ i, ↥((v i).D ⊓ K) →ₜ* Multiplicative ℤ_[p]) :
    ∃ l ∈ Homs K (Q ∪ Z), (∀ w ∈ T ∪ pPlaces p, w ∉ Z → ∀ x : K.toSubgroup, ↑x ∈ w.D → l x = 0) ∧
      ∀ i (x : K.toSubgroup) (hx : ↑x ∈ (v i).D), l x = (f i ⟨x, hx, x.2⟩).toAdd := by
  obtain ⟨T', h1, h2, h3⟩ := h.onto
  have hs := Set.union_subset h2 h1.pPlaces_subset
  obtain ⟨F, a, b, d⟩ := h3.exists_char v (fun i => hs (hT i)) hinj f
  exact ⟨fun x => (F x).toAdd, ⟨by simp, F.continuous, fun w hw => d w (fun e => hw (.inl e)) fun i e => hw (.inr (hZ i e))⟩,
    fun w hw hn => b w (hs hw) fun i e => hn (hZ i e), a⟩

theorem exists_anti (c : IsConj K g) (v : ι → Place p) (hT : ∀ i, v i ∈ T ∪ pPlaces p) (hinj : ∀ i j, ∀ k ∈ K, k • v i = v j → i = j)
    (hsep : ∀ i j, ∀ k ∈ K, k • v i ≠ g • v j) (hZ : ∀ i, (v i).prime K ⊆ Z) (hc : ∀ w, g • w ∈ Z → w ∈ Z)
    (f : ∀ i, ↥((v i).D ⊓ K) →ₜ* Multiplicative ℤ_[p]) :
    ∃ l ∈ Homs K (Q ∪ Z), c.Anti l ∧ (∀ w ∈ T ∪ pPlaces p, w ∉ Z → ∀ x : K.toSubgroup, ↑x ∈ w.D → l x = 0) ∧
      ∀ i (x : K.toSubgroup) (hx : ↑x ∈ (v i).D), l x = (f i ⟨x, hx, x.2⟩).toAdd := by
  obtain ⟨T', h1, h2, h3⟩ := h.saturate
  have hs := Set.union_subset h2 h1.pPlaces_subset
  obtain ⟨l, hl, a, b⟩ := h3.exists_hom v (fun i => .inl (hs (hT i))) hinj (Set.subset_iUnion _) f
  have hZ := Set.iUnion_subset hZ
  replace hl := Homs.mono (Set.union_subset_union_right _ hZ) hl
  have a' {w} (hw : w ∈ T') hn {x : K.toSubgroup} (hx : ↑x ∈ w.D) :=
    a (g • w) (.inl (h1.stable g trivial w hw)) hn (c.θ x) (Place.conj_mem_D_smul.2 hx)
  refine ⟨_, sub_mem hl (comp_θ c hl fun w => Or.imp (h.conj w).1 (hc w)), anti_sub c hl, fun w hw hn x hx => ?_, fun i x hx => ?_⟩
  · simp [a w (.inl (hs hw)) (fun e => hn (hZ e)) x hx, a' (hs hw) (fun e => hn (hc w (hZ e))) hx]
  · simp [b i x hx, a' (hs (hT i)) (fun e => let ⟨j, k, hk, e⟩ := Set.mem_iUnion.1 e; hsep j i k hk e) hx]

theorem exists_anti_P (c : IsConj K g) {E : ImagQuad p} (hE : K ≤ E.E) (hg : g ∉ E.E) {v : ι → Place p} (hv : IsReps K E.P v)
    (f : ∀ i, ↥((v i).D ⊓ K) →ₜ* Multiplicative ℤ_[p]) :
    ∃ l ∈ Homs K (Q ∪ pPlaces p), c.Anti l ∧ (∀ w ∈ T ∪ pPlaces p, w ∉ pPlaces p → ∀ x : K.toSubgroup, ↑x ∈ w.D → l x = 0) ∧
      ∀ i (x : K.toSubgroup) (hx : ↑x ∈ (v i).D), l x = (f i ⟨x, hx, x.2⟩).toAdd :=
  h.exists_anti c v (fun i => .inr (E.P_subset (hv.mem i))) hv.inj
    (fun i j k hk e => ((E.smul_mem_conjugatePlaces_iff hg).2 (hv.mem j)).2 (e ▸ (E.isPrimeSet_P (K := K.toSubgroup) hE).stable k hk _ (hv.mem i)))
    (fun i _ ⟨_, _, e⟩ => e ▸ Place.smul_mem_pPlaces.2 (E.P_subset (hv.mem i))) (by simp) f

theorem exists_ell (c : IsConj K g) {E : ImagQuad p} (hE : K ≤ E.E) (hg : g ∉ E.E) {m} (hm : m ∈ Homs K S) :
    ∃ l ∈ Homs K (Q ∪ pPlaces p), c.Anti l ∧ ∀ w ∈ E.P, ∀ x : K.toSubgroup, ↑x ∈ w.D → l x = m x := by
  obtain ⟨n, v, hv⟩ := (E.isPrimeSet_P (K := K.toSubgroup) hE).exists_reps
  obtain ⟨l, hl, ha, -, e⟩ := h.exists_anti_P c hE hg hv fun _ =>
    ⟨.mk' (fun x => .ofAdd (m ⟨x, x.2.2⟩)) fun x y => hm.1 ⟨x, x.2.2⟩ ⟨y, y.2.2⟩, hm.2.1.comp (continuous_subtype_val.subtype_mk _)⟩
  refine ⟨l, hl, ha, fun w hw x hx => sub_eq_zero.1 ?_⟩
  obtain ⟨i, hi⟩ := hv.surj w hw
  exact zero_smul_D (sub_mem (Homs.mono (Set.subset_univ _) hl) (Homs.mono (Set.subset_univ _) hm)) hi
    (fun x hx => sub_eq_zero.2 (e i x hx)) x hx

theorem exists_tame (z : ι → Marked p) (hz : ∀ i, (z i).IsDeep K) (hT : ∀ i, (z i).w ∈ T)
    (hinj : ∀ i j, ∀ k ∈ K, k • (z i).w = (z j).w → i = j) (a b : ι → ℤ_[p]) (hQ : Q ⊆ S) (hS : ∀ i, a i ≠ 0 → (z i).w.prime K ⊆ S) :
    ∃ l ∈ Tame K S, (∀ i, l (inK _ (z i).τ) = a i ∧ l (inK _ (z i).φ) = b i) ∧
      ∀ w ∈ T, (∀ i, w ∉ (z i).w.prime K) → ∀ x : K.toSubgroup, ↑x ∈ w.D → l x = 0 := by
  choose f hf using fun i => exists_local (hz i) (a i) (b i)
  obtain ⟨l, hl, h0, e⟩ := h.exists_hom (fun i => (z i).w) (fun i => .inl (hT i)) hinj (Set.subset_iUnion _) f
  refine ⟨l, ⟨⟨hl.1, hl.2.1, fun w hw => ?_⟩, fun w hw => h0 w (.inr hw) fun e => ?_⟩, fun i => hf i l (e i),
    fun w hw hn => h0 w (.inl hw) (by simpa)⟩
  · by_cases hi : ∃ i, w ∈ (z i).w.prime K
    · obtain ⟨i, hi⟩ := hi
      exact unram_of_τ hl (hz i) ((hf i l (e i)).1.trans (by_contra fun h => hw (hS i h hi))) hi
    · exact hl.2.2 w fun e => e.elim (fun e => hw (hQ e)) fun e => hi (Set.mem_iUnion.1 e)
  · obtain ⟨i, k, -, rfl⟩ := Set.mem_iUnion.1 e
    exact (hz i).moving.not_mem_pPlaces (by simpa using hw)

theorem hasChart (hJ : New K S J) (hT : ∀ q ∈ J, q.w ∈ T) : HasChart K Q J := by
  have key {S} := h.exists_tame (S := S) (fun q : J => q.1) (fun q => (hJ.std q q.2).toIsDeep) (fun q => hT q q.2)
    fun a b k hk e => Subtype.ext (hJ.distinct a a.2 b b.2 k hk e)
  refine ⟨?_, fun w hw => ?_⟩
  · choose x h1 h2 _ using fun w : Marked p => key (S := Q ∪ w.w.prime K) (fun q => if q.1 = w then 1 else 0) 0 Set.subset_union_left
      fun q e => by rw [(ite_ne_right_iff.1 e).1]; exact Set.subset_union_right
    exact ⟨x, fun w _ => h1 w, fun w hw => by simpa using (h2 w ⟨w, hw⟩).1, fun w _ z hz => (h2 w ⟨z, hz⟩).2⟩
  · obtain ⟨y, h1, h2, -⟩ := key 0 (fun q => if q.1 = w then 1 else 0) le_rfl (by simp)
    exact ⟨y, h1, by simpa using (h2 ⟨w, hw⟩).2, fun z hz e => by simpa [e] using (h2 ⟨z, hz⟩).2⟩

theorem exists_tame_anti (c : IsConj K g) (z : ι → Marked p) (hz : ∀ i, (z i).IsDeep K) (hT : ∀ i, (z i).w ∈ T)
    (hinj : ∀ i j, ∀ k ∈ K, k • (z i).w = (z j).w → i = j) (hsep : ∀ i j, ∀ k ∈ K, k • (z i).w ≠ g • (z j).w)
    (a b : ι → ℤ_[p]) (hQ : Q ⊆ S) (hS : ∀ i, a i ≠ 0 → (z i).w.prime K ⊆ S) (hc : ∀ w, g • w ∈ S → w ∈ S) :
    ∃ l ∈ Tame K S, c.Anti l ∧ (∀ i, l (inK _ (z i).τ) = a i ∧ l (inK _ (z i).φ) = b i) ∧
      ∀ w ∈ T, (∀ i, w ∉ (z i).w.prime K ∧ g • w ∉ (z i).w.prime K) → ∀ x : K.toSubgroup, ↑x ∈ w.D → l x = 0 := by
  obtain ⟨T', h1, h2, h3⟩ := h.saturate
  obtain ⟨l, hl, e, h0⟩ := h3.exists_tame z hz (fun i => h2 (hT i)) hinj a b hQ hS
  have h0' {w} (hw : w ∈ T) hn (x : K.toSubgroup) (hx : ↑x ∈ w.D) :=
    h0 (g • w) (h1.stable g trivial w (h2 hw)) hn (c.θ x) (Place.conj_mem_D_smul.2 hx)
  refine ⟨_, sub_mem hl (tame_θ c hl hc), anti_sub c hl.1, fun i => ?_, fun w hw hn x hx => ?_⟩
  · have := h0' (hT i) fun j ⟨k, hk, e⟩ => hsep j i k hk e
    simp [e i, this (inK _ (z i).τ) (by rw [inK_of_mem (hz i).isTau.1.2]; exact Place.I_le_D _ (hz i).isTau.1.1),
      this (inK _ (z i).φ) (by rw [inK_of_mem (hz i).isFrob.1]; exact (hz i).isFrob.mem_D)]
  · simp [h0 w (h2 hw) (fun i => (hn i).1) x hx, h0' hw (fun i => (hn i).2) x hx]

theorem exists_star (c : IsConj K g) (hZ : IsPrimeSet K Z) (hT : Z ⊆ T) (hc : ∀ w ∈ Z, g • w ∈ Z) (hd : ∀ w ∈ Z, w.IsDeep K)
    (hs : ∀ w ∈ Z, g • w ∉ w.prime K) :
    (∃ l ∈ Tame K (Q ∪ Z), c.Anti l ∧ ∀ w ∈ Z, ∃ σ : K.toSubgroup, ↑σ ∈ w.I ∧ l σ = 1) ∧
    ∃ l ∈ Tame K Q, c.Anti l ∧ ∀ w ∈ Z, ∃ φ : K.toSubgroup, ↑φ ∈ w.D ∧ l φ = 1 := by
  let Y := {w ∈ Z | WellOrderingRel (w.prime K) ((g • w).prime K)}
  have h2 (w : Place p) : (g • g • w).prime K = w.prime K := Place.prime_eq_of_mem ⟨_, c.sq, mul_smul _ _ _⟩
  have hY : IsPrimeSet K Y := ⟨fun k hk w hw => ⟨hZ.stable k hk w hw.1, by
    rw [Place.prime_eq_of_mem (w := w) (v := k • w) ⟨k, hk, rfl⟩,
      Place.prime_eq_of_mem (K := K.toSubgroup) (w := g • w) (v := g • k • w) ⟨_, (c.conj k).2 hk, by simp [mul_smul]⟩]
    exact hw.2⟩, hZ.finite.subset (Set.image_mono fun _ h => h.1)⟩
  obtain ⟨n, v, hv⟩ := hY.exists_reps
  choose z hw hz using fun i => (hd _ (hv.mem i).1).1.exists_marked K
  obtain rfl := funext hw
  have hz i : (z i).IsDeep K := ⟨hz i, hd _ (hv.mem i).1⟩
  have key {S} := h.exists_tame_anti (S := S) c z hz (fun i => hT (hv.mem i).1) hv.inj fun i j k hk e => by
    have := (hY.stable k hk _ (hv.mem i)).2
    rw [e, h2] at this
    exact asymm this (hv.mem j).2
  have tr {S l} (hl : l ∈ Homs K S) (ha : c.Anti l) {w} (hw : w ∈ Z) : ∃ (i : _) (y : 𝔾 p), y • (z i).w = w ∧
      ∀ x ∈ K, ∀ H : Subgroup (𝔾 p), y * x * y⁻¹ ∈ H → ∃ σ : K.toSubgroup, ↑σ ∈ H ∧ l σ = l (inK _ x) := by
    rcases trichotomous_of WellOrderingRel (w.prime K) ((g • w).prime K) with e | e | e
    · obtain ⟨i, k, hk, e⟩ := hv.surj w ⟨hw, e⟩
      exact ⟨i, k, e, fun x hx H hH => ⟨_, by rwa [inK_of_mem (K := K.toSubgroup) hx], Homs.conj hl ⟨k, hk⟩ _⟩⟩
    · exact (hs w hw (e ▸ Place.mem_prime_self _ _)).elim
    · obtain ⟨i, k, hk, e⟩ := hv.surj _ (hY.stable _ (inv_mem c.sq) (g • w) ⟨hc w hw, by rwa [h2]⟩)
      refine ⟨i, g * k, by simp [mul_smul, e], fun x hx H hH => ⟨(c.θ (⟨k, hk⟩ * inK _ x * (⟨k, hk⟩ : K.toSubgroup)⁻¹))⁻¹, ?_, ?_⟩⟩
      · rw [inK_of_mem (K := K.toSubgroup) hx]; simpa [mul_assoc] using inv_mem hH
      · rw [Homs.inv hl, ha, neg_neg, Homs.conj hl]
  constructor
  · obtain ⟨l, hl, ha, e, -⟩ := key (S := Q ∪ Z) 1 0 Set.subset_union_left (fun i _ _ ⟨k, hk, e⟩ => .inr (e ▸ hZ.stable k hk _ (hv.mem i).1))
      fun w => Or.imp (h.conj w).1 (conj_iff c hZ.stable hc w).1
    refine ⟨l, hl, ha, fun w hw => ?_⟩
    obtain ⟨i, y, rfl, t⟩ := tr hl.1 ha hw
    exact (t _ (hz i).isTau.1.2 _ (Place.conj_mem_I_smul.2 (hz i).isTau.1.1)).imp fun _ h => ⟨h.1, h.2.trans (e i).1⟩
  · obtain ⟨l, hl, ha, e, -⟩ := key 0 1 le_rfl (by simp) fun w => (h.conj w).1
    refine ⟨l, hl, ha, fun w hw => ?_⟩
    obtain ⟨i, y, rfl, t⟩ := tr hl.1 ha hw
    exact (t _ (hz i).isFrob.1 _ (Place.conj_mem_D_smul.2 (hz i).isFrob.mem_D)).imp fun _ h => ⟨h.1, h.2.trans (e i).2⟩

theorem exists_tau (hq : q.IsDeep K) (hQ : q.w ∉ Q) : ∃ l ∈ Tame K (Q ∪ q.w.prime K), l (inK _ q.τ) = 1 := by
  obtain ⟨m, hm, h1⟩ := h.uniform q hq hQ
  obtain ⟨n, v, hv⟩ := (isLevel_pPlaces K.toSubgroup).toIsPrimeSet.exists_reps
  obtain ⟨l, hl, -, e⟩ := h.exists_hom (Z := pPlaces p) v (fun i => .inr (hv.mem i)) hv.inj
    (fun i _ ⟨_, _, e⟩ => e ▸ Place.smul_mem_pPlaces.2 (hv.mem i)) fun _ =>
    ⟨.mk' (fun x => .ofAdd (m ⟨x, x.2.2⟩)) fun x y => hm.1 ⟨x, x.2.2⟩ ⟨y, y.2.2⟩, hm.2.1.comp (continuous_subtype_val.subtype_mk _)⟩
  have hs := sub_mem (Homs.mono (Set.subset_univ _) hm) (Homs.mono (Set.subset_univ _) hl)
  have h0 : ∀ w ∈ pPlaces p, ∀ x : K.toSubgroup, ↑x ∈ w.D → (m - l) x = 0 := fun w hw =>
    (hv.surj w hw).elim fun i hi => zero_smul_D hs hi fun x hx => sub_eq_zero.2 (e i x hx).symm
  refine ⟨m - l, ⟨⟨hs.1, hs.2.1, fun w hw x hx => ?_⟩, h0⟩, ?_⟩
  · by_cases hp : w ∈ pPlaces p
    · exact h0 w hp x (w.I_le_D hx)
    · simp [hm.2.2 w hw x hx, hl.2.2 w (not_or_intro (fun e => hw (.inl e)) hp) x hx]
  · simp [h1, hl.2.2 q.w (not_or_intro hQ hq.moving.not_mem_pPlaces) (inK _ q.τ) (by rw [inK_of_mem hq.isTau.1.2]; exact hq.isTau.1.1)]

theorem exists_isDual (hp : p ≠ 2) (c : IsConj K g) : ∃ x : Marked p → K.toSubgroup → ℤ_[p], (∀ q, c.Anti (x q)) ∧
    ∀ J : Finset (Marked p), (∀ q ∈ J, q.IsDeep K ∧ ∃ y ∈ q.w.D, y * g⁻¹ ∈ K ∧ eps p y = -1 ∧ q.φ = y * y) → IsDual K Q J x := by
  have key (q : Marked p) : ∃ x, c.Anti x ∧ ((q.IsDeep K ∧ ∃ y ∈ q.w.D, y * g⁻¹ ∈ K ∧ eps p y = -1 ∧ q.φ = y * y) →
      x ∈ Tame K (Q ∪ q.w.prime K) ∧ x (inK _ q.τ) = 1) := by
    by_cases hq : q.IsDeep K ∧ ∃ y ∈ q.w.D, y * g⁻¹ ∈ K ∧ eps p y = -1 ∧ q.φ = y * y
    swap; · exact ⟨0, fun _ => by simp, fun h => (hq h).elim⟩
    obtain ⟨hq, y, hD, hy, hε, -⟩ := hq
    obtain ⟨l, hl, h1⟩ := h.exists_tau hq fun e => c.not_mem (inv_mem_iff.1 ((K.toSubgroup.mul_mem_cancel_left (h.degree _ e hD)).1 hy))
    obtain ⟨t, ht⟩ := (TorusCoord.isUnit_two hp).exists_left_inv
    have hI := hq.isTau.1.1
    have hτ := Place.eps_eq_one_of_mem_I hq.moving.not_mem_pPlaces hI
    have e : q.τ * (y * q.τ * y⁻¹) = 1 := hq.moving.tame_injOn (q.w.I.mul_mem hI (Place.conj_mem_I hD hI)) q.w.I.one_mem (by
      have : q.w.tame 1 = 0 := by simpa using q.w.tame_mul 1 1
      rw [q.w.tame_mul, q.w.tame_conj y hτ, hτ, hε, this]; simp)
    replace e : inK _ q.τ * (⟨_, hy⟩ * c.θ (inK _ q.τ) * (⟨_, hy⟩ : K.toSubgroup)⁻¹) = 1 := by
      rw [inK_of_mem hq.isTau.1.2]; ext; simpa [mul_assoc] using e
    replace e := congrArg l e
    rw [hl.1.1, Homs.conj hl.1, Homs.one hl.1] at e
    refine ⟨t • (l - l ∘ c.θ), fun x => by rw [Pi.smul_apply, anti_sub c hl.1 x, smul_neg]; rfl, fun _ =>
      ⟨Submodule.smul_mem _ _ (sub_mem hl (tame_θ c hl fun w => Or.imp (h.conj w).1 (conj_iff c (q.w.isPrimeSet_prime _).stable ?_ w).1)), ?_⟩⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨_, mul_mem ((c.conj k).2 hk) (inv_mem hy), by simp [mul_smul, Place.mem_D.1 (inv_mem hD)]⟩
    · change t * (l _ - l (c.θ _)) = 1
      linear_combination ht - t * e + 2 * t * h1
  choose x ha hx using key
  refine ⟨x, ha, fun J hJ => ⟨fun w hw => (hx w (hJ w hw)).1, fun w hw => (hx w (hJ w hw)).2, fun w hw z hz => ?_⟩⟩
  obtain ⟨hq, y, -, hy, -, e⟩ := hJ z hz
  exact (ha w).sq (hx w (hJ w hw)).1.1 hy (by rwa [inK_of_mem hq.isFrob.1])
end AuxSet
end ArtinSoluble.D
