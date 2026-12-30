import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Main
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Simple
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {V : F.Lev} {N n m : ℕ} {O A : Type} [CommRing O] [IsCoef p O] [CommRing A]
  {𝔰 : Ideal (S.𝔸 O N)}

theorem dvdOver_of_good [CA.IsCNL A] [PComplete p A] {θ Θ : S.BoundedMeasures 𝔰} {ρ : Pt O (S.Tor N) A} (hρ : S.Near ρ) (le : ρ.centre ≤ 𝔰)
    (hS : S.Large) (hST : S ≤ T) (hV : V.IsDeep) (hi : V.zeta ∉ fib V ℤ_[p]) {𝓝 ψ} (hF : ∀ i, IsFrame T 𝓝 ψ (others ρ i)) (hA : Adm T 𝓝 V)
    (hs : ∀ 𝔭 ∈ quots S ρ.centre, Spares S V 𝔭) (hr : ∀ U (h : Adm T 𝓝 U), Reduces θ m (hST.trans h.1.le))
    (hθ : ∀ i, IsSystem T 𝓝 (others ρ i) m (expand θ ρ i)) (hΘ : ∀ i, IsSystem T 𝓝 (others ρ i) m (expand Θ ρ i))
    (ht : tors O _ ≤ RingHom.ker ρ)
    (H : ∀ i U, Adm T 𝓝 U → ∀ 𝔓, IsGood U ψ (others ρ i U) 𝔓 → DvdAt U 𝔓 (expand θ ρ i U) (expand Θ ρ i U)) : DvdOver θ Θ V ρ := by
  refine dvdOver_of_formal _ hi (hr V hA) hρ le ht fun i 𝔓 h𝔓 => ?_
  have := h𝔓.1.1
  have d : S.DeepLE V := ⟨hST.trans hA.1.le, fun w a b => (hV w a).resolve_left fun h => b (S.isLevel.pPlaces_subset h)⟩
  have f : fib V A ≤ 𝔓 := le_sup_left.trans h𝔓.1.2
  have pl : IsPlain V (𝔓.comap (coef V A)) := isPlain_of_height (full_mono hS.toFull d)
    (by simpa using f (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (PComplete.mem_maximalIdeal p A))))
    ((height_comap_le (f := fun _ : Fin 1 => coef V A V.zeta) (by rwa [Set.range_const])).trans (by norm_num))
  obtain ⟨U, l, hU, sp, L, co⟩ := hA.exists_admissible_larger_level (hF i).finite (hF i).plain pl (exists_level_large_coprime hS.toFull d hρ.seed hs)
  obtain ⟨c⟩ := FormalExpansion.nonempty_co U.LevelClassGroup
  have D := c.mem_iff.2 <| Ideal.mem_span_singleton.2 <| FormalExpansion.formal c hρ le ht (dvdOver_of_formal _ (FormalExpansion.zeta_large L) (hr U hU) hρ le ht fun k 𝔔 h =>
    dvdAt_of_good (hF k) (hθ k) (hΘ k) (H k) hU L.l2 ⟨h, co A ρ rfl k 𝔔 h⟩ fun w m _ => hV w (hA.1.le m)) i
  obtain ⟨a, -, ha⟩ := (hθ i).lower hA hU l f sp
  obtain ⟨b, n, hb⟩ := (hΘ i).lower hA hU l f sp
  suffices K : tors A U.LevelClassGroup ⊔ .span {expand θ ρ i U} ≤ (tors A V.LevelClassGroup ⊔ .span {expand θ ρ i V}).comap (push A (Lev.lower l)) from
    ⟨b, n, hb ▸ K D⟩
  refine sup_le (augIdeal_le.2 fun g h => Ideal.mem_comap.2 (Ideal.mem_sup_left ?_))
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_comap.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨a, ha.symm⟩))))
  exact Ideal.subset_span ⟨Lev.lower l g, (Lev.lower l).toMonoidHom.isOfFinOrder h, by simp⟩

end ArtinAllFields.BaseChange₃
