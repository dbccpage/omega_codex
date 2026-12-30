import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Control.ConicalPoset
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Control.Reflections
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Boundedness.Flags
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Cx.OrdinaryControl
open Matrix Module Ch Lc Topology
variable {p n N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
  {G A : Type} [Group G] [AddCommGroup A] [Module R A] {ρ : Representation R G W}
open Bd

theorem differential_mapRange {σ : Representation R G A} (f : W →ₗ[R] A) (e : ∀ g w, f (ρ g w) = σ g (f w)) (k c) :
    Top.HomotopyCayleyHamilton.dd σ (k + 1) k (Finsupp.mapRange.linearMap f c) = Finsupp.mapRange.linearMap f (Top.HomotopyCayleyHamilton.dd ρ (k + 1) k c) := by
  have cls {k} (x : Fin (k + 1) → G) (w) : Finsupp.mapRange.linearMap f (Bar.cls ρ x w) = Bar.cls σ x (f w) := by simp [Bar.cls_apply, e]
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y a b => simp only [map_add, a, b]
  | single g w => simp only [← Bar.cls_partialProd (ρ := ρ), cls, Bar.dd_cls_eq_alternating_sum, map_sum, map_zsmul]

theorem acyclic_retract {σ : Representation R G A} (h : Acyclic σ) (i : W →ₗ[R] A) (r : A →ₗ[R] W) (hi : ∀ g w, i (ρ g w) = σ g (i w))
    (hr : ∀ g a, r (σ g a) = ρ g (r a)) (e : ∀ w, r (i w) = w) : Acyclic ρ := fun k c z => by
  obtain ⟨b, hb⟩ := h k (Finsupp.mapRange.linearMap i c) (by rw [differential_mapRange i hi, z, map_zero])
  exact ⟨Finsupp.mapRange.linearMap r b, by rw [differential_mapRange r hr, hb]; ext; simp [e]⟩

theorem exact_point [Finite G] (lev : IsLev p S) (pos : n ≠ 0) {𝓘 b} (pr : IsProper n 𝓘) (ι : G →* GeneralLinearOver K (n + 1)) {a : GA K (n + 1)}
    {Φ : Sys R G (SubspaceFlagVertex K (n + 1)) A} {e} (h : IsPt ρ Φ e fun s => ∃ F ∈ {F | ¬ X.Allows (X.allow S (step n 𝓘 {b})) F a}, Shares s F)
    (st : ∀ g F, ¬ X.Allows (X.allow S (step n 𝓘 {b})) F a → ¬ X.Allows (X.allow S (step n 𝓘 {b})) (CoordSubspace.move (ι g) F) a)
    (act : Φ.act = fun γ i => ι γ • i) (hyp : ∀ g, ∀ v ∈ S, ∀ j : Fin n, (evG v (a⁻¹ * X.emb (ι g) * a)).val (.last n) j.castSucc = 0)
    (ac : ∀ H : Subgroup G, (∀ g ∈ H, Refl X a (ι g) → ι g = 1) → Acyclic (ρ.comp H.subtype)) {k : ℤ} (lt : 2 * n + 4 < k) : ExactAt Φ.Ch k := by
  by_cases! no : ∀ g, Refl X a (ι g) → ι g = 1
  · exact h.exactAt act st (fun H => ac H fun g _ => no g) (by omega)
  obtain ⟨r, hr, ne⟩ := no
  obtain ⟨l, V, ax, fix, stl, stV, free⟩ := exists_axis ι lev hyp hr ne
  have split (g F) : CoordSubspace.move (ι g) F ≤ V ∨ l ≤ CoordSubspace.move (ι g) F ↔ F ≤ V ∨ l ≤ F := by
    conv_lhs => rw [← show Tr.moveIso (ι g) V = V from stV g, ← show Tr.moveIso (ι g) l = l from stl g]
    simp only [Tr.move_eq, OrderIso.le_iff_le]
  let Q := {F | ¬ X.Allows (X.allow S (step n 𝓘 {b})) F a ∧ (F ≤ V ∨ l ≤ F)}
  have stQ (g) (F) (m : F ∈ Q) : CoordSubspace.move (ι g) F ∈ Q := ⟨st g F m.1, (split g F).2 m.2⟩
  let Ψ : Sys R G (SubspaceFlagVertex K (n + 1)) W := ⟨Φ.act, fun g => ρ g, fun _ => ⊤, fun s => upon R W (∃ F ∈ Q, Shares s F)⟩
  have val : Ψ.Valid := ⟨h.valid.1, h.valid.2, h.valid.3, fun g => (ρ g).isLinear, by simp [Ψ], by simp [Ψ], fun _ _ _ _ => le_rfl,
    fun _ _ _ le _ => Or.imp_right fun ⟨F, q, sh⟩ => ⟨F, q, fun v m => sh v (le m)⟩, fun _ _ _ => id,
    fun g s w => Or.imp (fun z : w = 0 => (congrArg (ρ g) z).trans (map_zero _)) fun ⟨F, q, sh⟩ => ⟨_, stQ g F q, List.forall_mem_map.2 fun v m => by simp only [Ψ, act]; exact ⟨F, sh v m, rfl⟩⟩⟩
  refine IsPt.exactAt_rel act (ρ := ρ) (ev := e) (Ψ := Ψ) (ev' := id) (Q := Q) (P := {F | ¬ X.Allows (X.allow S (step n 𝓘 {b})) F a} \ {F | F ≤ V ∨ l ≤ F})
    (by rwa [← Set.diff_union_inter {F | ¬ X.Allows _ F a} {F | F ≤ V ∨ l ≤ F}] at h)
    ⟨val, fun _ => ⟨by simp, by simp⟩, fun _ w => ⟨w, trivial, rfl⟩, fun _ _ _ _ => rfl, fun _ _ _ => .rfl⟩ rfl
    (fun g F m => ⟨st g F m.1, mt (split g F).1 m.2⟩) stQ
    (fun F m H fx => ac H fun g hg r => free g F r (fx g hg) (m.2 ∘ Or.inl) (m.2 ∘ Or.inr)) (by omega) ?_
  obtain ⟨c, m⟩ | ⟨c, m⟩ := ax.cone (b := b) lev pr pos fix
  · exact exact_of_sup (Q := Q) val ι (congrFun₂ act) (fun _ _ => le_rfl) (fun _ _ k _ => Or.imp_right k) (fun _ k _ _ => Or.inr k) c stl m k
  · exact exact_of_inf (Q := Q) val ι (congrFun₂ act) (fun _ _ => le_rfl) (fun _ _ k _ => Or.imp_right k) (fun _ k _ _ => Or.inr k) c stV m k

end ArtinAllFields.Cx.OrdinaryControl
