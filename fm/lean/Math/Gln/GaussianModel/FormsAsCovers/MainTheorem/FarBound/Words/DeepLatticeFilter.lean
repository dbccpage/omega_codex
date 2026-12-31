import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.ApproximateLatticeBasis
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.RelatedWords

noncomputable section

namespace FormsAsCovers.Summit.Far.Words.Lat

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Pair
open scoped ENNReal NNReal

variable {K Φ ι G : Type} [OpField K] [OpField Φ] [Consts K Φ] {Λ : Degrees K Φ} {A : Subring Φ} {S : Set Site} {P : Lat Λ} {η : ℝ} {I : Type*} {l : Filter I}
  {𝓐 : Set (Subring Φ)} {𝒩 : Set Φ} {m : ℝ≥0}

theorem _root_.FormsAsCovers.Summit.Far.Degrees.pow_mem (Λ : Degrees K Φ) {x c} (m : x ∈ Λ.sec c) (j : ℕ) : x ^ j ∈ Λ.sec (c * j) := by
  induction j with
  | zero => simpa using Λ.one_mem 0
  | succ j h => exact pow_succ x j ▸ Λ.mul h m

variable (P 𝒩) in
def Nil : Prop := ∀ x ∈ 𝒩, ∃ j : ℕ, P.hi ≤ P.lo.comap (P.φ (x ^ j))

variable (Λ 𝓐 𝒩 m) in
def deep : Filter (Lat Λ) := 𝓟 {P | length _ (P.row 0) ⊥ ≤ m ∧ P.Nil 𝒩} ⊓ (⨅ c, (𝓝 0).comap fun P => length P.V (P.row c) (P.row 0)) ⊓
  ⨅ A ∈ 𝓐, (𝓝 0).comap fun P => length P.V (P.hi ⊓ P.span A P.lo) P.lo

theorem tendsto_deep {P : I → Lat Λ} (t : ∀ A ∈ 𝓐, Λ.IsTame A) : Tendsto P l (deep Λ 𝓐 𝒩 m) ↔ IsDeep l P 𝓐 ∧ ∀ᶠ i in l, length _ ((P i).row 0) ⊥ ≤ m ∧ (P i).Nil 𝒩 := by
  simp only [deep, tendsto_inf, tendsto_iInf, tendsto_principal, tendsto_comap_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨⟨m, a.mono fun _ => And.left⟩, b, t, c⟩, a⟩, fun ⟨h, a⟩ => ⟨⟨a, h.narrow⟩, h.pure⟩⟩

variable [Serves K Φ]

theorem IsDeep.moved {P : I → Lat Λ} (h : IsDeep l P 𝓐) (J) : IsDeep l (P · |>.move J) 𝓐 := ⟨h.bounded, h.narrow, h.tame, fun A m => by
  have t := h.tame A m
  refine IsDeep.squeeze (by simpa only [add_zero] using (h.pure A m).add ((h.move J (𝓑 := ∅) nofun).tendsto (fun _ => between_hi _) t)) fun i => ?_
  have eq (P : Lat Λ) : length _ (P.pair t).hi (P.pair t).lo + length _ (P.hi ⊓ P.span A P.lo) P.lo = length _ P.hi P.lo + length _ (P.span A P.hi) (P.hi ⊔ P.span A P.lo) := by
    have a := (length P.V).sup_left P.hi (P.span A P.hi) (P.span A P.lo)
    have b := (length P.V).inf_right P.hi (P.span A P.lo) P.lo
    rw [sup_eq_right.2 le_word] at a
    rw [inf_eq_right.2 (show P.lo ≤ P.span A P.lo from le_word)] at b
    rw [b, add_right_comm, ← a]; rfl
  have same := congrFun ((P i).type_move (G := Empty) (J := J) (x := 0) (w := 0) t Set.countable_empty nofun nofun nofun nofun) (.image 1)
  rw [Ops.type_one, Ops.type_one] at same
  replace same : length _ ((P i).pair t).hi ((P i).pair t).lo = length _ (((P i).move J).pair t).hi (((P i).move J).pair t).lo :=
    (ENNReal.toReal_eq_toReal_iff' (Pair.finite _) (Pair.finite _)).1 same
  refine ENNReal.le_of_add_le_add_left (a := length _ ((P i).pair t).hi ((P i).pair t).lo) (Pair.finite _) ?_
  rw [← add_assoc, eq, same, eq ((P i).move J)]
  exact add_le_add_left le_self_add _⟩

theorem closed_deep (t : ∀ A ∈ 𝓐, Λ.IsTame A) (scalar : ∀ x ∈ 𝒩, Lies ∅ x ∧ ∃ c, x ∈ Λ.sec c) : Closed (deep Λ 𝓐 𝒩 m) := by
  obtain ⟨h, k⟩ := (tendsto_deep t).1 (tendsto_id (x := deep Λ 𝓐 𝒩 m))
  refine ⟨fun J => (tendsto_deep t).2 ⟨h.moved J, k.mono fun P k => ⟨k.1, fun x i => (k.2 x i).imp fun j l => ?_⟩⟩, fun e => ?_, fun e => ?_⟩
  · exact l.trans_eq (congrArg (P.lo.comap <| P.φ ·) (by rw [map_pow, moveHom_apply, move_eq_self J (scalar x i).1 nofun]))
  · have c := tendsto_comap (f := Sigma.fst (β := fun P : Lat Λ => {Z // P.Between Z})) (x := deep Λ 𝓐 𝒩 m)
    exact (eventually_comap.1 (((tendsto_deep t).2 ⟨(h.comp c).quot (·.2.2), (c.eventually k).mono fun z k =>
      ⟨k.1, fun x i => (k.2 x i).imp fun _ l => l.trans (Submodule.comap_mono z.2.2.lo)⟩⟩).eventually e)).mono fun P h Z z => h ⟨P, Z, z⟩ rfl
  have c := tendsto_comap (f := Sigma.fst (β := fun P : Lat Λ => Ext P.N P.V)) (x := deep Λ 𝓐 𝒩 m)
  refine (eventually_comap.1 (((tendsto_deep t).2 ⟨(h.comp c).ext (·.2), (c.eventually k).mono fun ⟨P, E⟩ k =>
    ⟨(E.len (P.finite 0)).trans_le k.1, fun x i => (k.2 x i).imp fun j l => iSup_le fun n v mem => ?_⟩⟩).eventually e)).mono fun P h E => h ⟨P, E⟩ rfl
  obtain ⟨c, s⟩ := (scalar x i).2
  exact Submodule.mem_iSup_of_mem _ (E.mem (f := P.φ (x ^ j)) (P.finite n) (P.small (n + c * j) P.lo) (fun v i => ⟨P.keeps (Λ.pow_mem s j) i, l (P.row_le n i)⟩) mem)

end FormsAsCovers.Summit.Far.Words.Lat
