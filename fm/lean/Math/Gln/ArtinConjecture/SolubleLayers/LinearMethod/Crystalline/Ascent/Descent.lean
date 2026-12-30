import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Descent.OneTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Descent.FineTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Descent.BoundedRestriction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Collision
namespace ArtinSoluble.L.Crys.Geo
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] {S' : Site p C A ν}
  {X : Geo S} {X' : Geo S'} {F : S.Frames} {F' : S'.Frames} {ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A}

theorem Step.Ascends.descends {E : X.Step X'} {M : S.Comp ρ} {M' : S'.Comp ρ} (a : E.Ascends M M') (h : X.Has ρ)
    {χ : S.X} (c : χ ∈ S.clean) (c' : χ.comp E.φ ∈ S'.clean) {i} (hi : i ∈ S.up)
    (sp : ∃ N ≠ 0, ∀ g, ((χ (S.π S.v g) : C) * S.ψ₀ (S.v, i) g) ^ N = (S.eps (S.π S.v g) : C) ^ N) :
    Layer.Descends ⟨S, F, M⟩ ⟨S', F', M'⟩ i χ (χ.comp E.φ) := by
  intro L (N : S.Comp L.U) (N' : S'.Comp L.U) T (ad : L.Adapted S) n n' (s : M.Std N T.π T.I) _ z
    (van : F'.blocks.Vanish M' N' T i (χ.comp E.φ))
  show F.blocks.Vanish M N T i χ
  intro k hk
  have := S.charZero
  choose R uniq bd using Desc.exists_res E
  have fine := Desc.fine E c c'
  have res : ∀ᶠ m in Filter.atTop, ∃ y, E.Res X.ι₀ (S.seq χ m) 0 (k m) y ∧
      ∀ b, y b ∈ S'.Z₀ b ((S.seq χ m).comp E.φ) ∧ y b = R b (S.seq χ m) (k m) := by
    filter_upwards [fine, hk.mem] with m f mem
    obtain ⟨x, hx, -, li, sp, -⟩ := Desc.exists_pos f.gen mem 0 fun _ => rfl
    obtain ⟨y, x', -, s, a⟩ := a _ f x hx li
    obtain ⟨v, -, v', hv', -, r, -⟩ := a _ sp
    have Z (b) := Site.red_mem (Desc.vec_mem s.mem' hv' b)
    exact ⟨_, r, fun b => ⟨Z b, uniq b _ _ _ f.gen'.1 r (Z b).2.1⟩⟩
  obtain ⟨w', u', ev, lim⟩ := van (fun m b => R b (S.seq χ m) (k m))
    ⟨res.mono fun m ⟨y, _, h⟩ b => by rw [← Desc.seq_comp, ← (h b).2]; exact (h b).1, fun b => bd b χ k c' hk.bd, fun j up ne => by
      obtain ⟨P, d, w, x, hw, hx, e⟩ := Desc.high E F F' c c' sp ne (hk.high j (E.below.up ▸ up) ne)
      refine ⟨P, d, w, x, hw, hx, ?_⟩
      filter_upwards [e, res, fine, hk.mem] with m e ⟨y, r, h⟩ f mem
      exact (h (S'.v, j)).2.symm.trans ((funext (Desc.res_v E f.gen'.1 r (mem _) (h _).1.2.1)).trans e)⟩
  obtain ⟨e⟩ := s.err
  have key : ∀ᶠ m in Filter.atTop, ∃ (w : S.V A) (u : S.β → A),
      (M.Gauge N T.π T.I (S.seq χ m) u ∧ ∀ b, w b ∈ S.Z b (S.seq χ m) ∧ red C (w b) = k m b) ∧
      ∀ g, Desc.down E (S.seq χ m) i (fun g => T.μ (M'.diff N' T.π (S'.seq (χ.comp E.φ) m) (u' m) (w' m) (S'.v, i) g)) g / p =
        T.μ (M.diff N T.π (S.seq χ m) u w (S.v, i) g) := by
    filter_upwards [ev, fine, hk.mem] with m ev f mem
    rw [← Desc.seq_comp] at ev ⊢
    generalize S.seq χ m = ξ at ev f mem
    choose w hw ew using fun b => Site.exists_red f.gen (mem b)
    have G := e.gauge ξ f.gen
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 <| Desc.descent E ad f n n' h (fun g i j => ⟨s.comm g i j, z g i j⟩) G ev.1 a hw
      (fun b => (ev.2 b).1) (fun y b r z => by rw [(ev.2 b).2]; exact uniq b _ _ _ f.gen'.1 (by simpa only [ew] using r) z) (i := i) (by
        simp only [e.sum f.gen hw, ← Finset.sum_fn]
        exact sum_mem fun b _ => e.mem ad.rep z f.gen (Site.red_mem (hw b)) i)
    obtain ⟨G', sh⟩ := G.shift f.gen (Pi.single (S.v, i) (-d / p)) fun b n => Pi.single_eq_of_ne (by rintro rfl; exact n ⟨rfl, hi⟩) _
    refine ⟨w, _, ⟨G', fun b => ⟨hw b, ew b⟩⟩, fun g => ?_⟩
    rw [sh w hw, Pi.single_eq_same, eq_add_of_sub_eq hd.symm, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
    have : (p : C) ≠ 0 := NeZero.ne _
    field_simp; ring
  obtain ⟨w, key⟩ := key.choice
  obtain ⟨u, key⟩ := key.choice
  refine ⟨w, u, key.mono fun _ => And.left, fun g => ?_⟩
  simpa only [zero_div] using ((Desc.tendsto_down E c' i lim g).div_const (p : C)).congr' (key.mono fun _ h => h.2 g)

end ArtinSoluble.L.Crys.Geo
