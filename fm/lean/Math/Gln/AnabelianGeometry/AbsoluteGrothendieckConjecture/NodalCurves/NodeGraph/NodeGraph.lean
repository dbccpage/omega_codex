import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.SideFlags
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.BothSidesCuspGroup

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem pre_asm : graphOfGroupsFromDouble p := by
  intro F _ _ _ _ _ _ g n k x c R I S gv nv α β y ωs a σ m hn h1 h2 h3 h4 h5 h6 hcnt h7 h8 h9
  obtain ⟨fl, hfl, f1, f2, f3⟩ := pre_flags (fun f => I (ωs f)) h3 h4
  have hIf : ∀ b : GraphFlag k n, I (ωs (fl b)) := fun b => (f3 _).2 ⟨b, rfl⟩
  have : Nonempty {ω : Fin R // I ω} := ⟨⟨_, hIf (Sum.inr ⟨0, hn⟩)⟩⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, Nat.card {ω : Fin R // I ω} = r + 1 :=
    Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  let e : Fin (r + 1) ≃ {ω : Fin R // I ω} := (Finite.equivFinOfCardEq hr).symm
  let ι : Fin (r + 1) → Fin R := fun v => (e v).1
  have hι : Function.Injective ι := Subtype.val_injective.comp e.injective
  have hI : ∀ ω : Fin R, I ω ↔ ∃ v : Fin (r + 1), ι v = ω := fun ω =>
    ⟨fun h => ⟨e.symm ⟨ω, h⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩, by
      rintro ⟨v, rfl⟩
      exact (e v).2⟩
  choose vx hvx using fun b : GraphFlag k n => (hI _).1 (hIf b)
  choose E hE using pre_ev ι hι ωs fl hfl vx hvx fun f v h => (f3 f).1 (h ▸ (hI _).2 ⟨v, rfl⟩)
  refine pre_build p x c S gv nv α β y ωs a (fun f => Fam (MonoidHom.id F) (MonoidHom.id F) x c f.1) ι fl vx
    hvx E hE (fun j s => by rw [f1]; exact pre_fam_i _ _ x c j) (fun j => by
      show Fam _ _ x c (fl (Sum.inr j)).1 = _
      rw [f2]
      exact pre_fam_b _ _ x c j) h1 h2 ?_ ?_
  · choose φ _ using fun ω : Fin R => (h1 ω).2.2
    have s1 := pre_split I σ ι hι hI h5 gv
    have s2 := pre_split I σ ι hι hI h5 nv
    have s3 := pre_split I σ ι hι hI h5 (fun _ => 1)
    have c1 := pre_fib ωs nv φ
    have c2 := pre_fib vx (fun v => nv (ι v)) (fun v => (φ (ι v)).trans (E v))
    have c3 : ∑ v : Fin (r + 1), (2 * gv (σ (ι v)) + nv (σ (ι v))) =
        ∑ v : Fin (r + 1), (2 * gv (ι v) + nv (ι v)) := Finset.sum_congr rfl fun v _ => by
      have hn' : ¬ I (σ (ι v)) := fun q => (h5 _).2.1 q ((hI _).2 ⟨v, rfl⟩)
      rw [pre_rk p _ (h6 _ hn') (h1 _).2.1 (h1 _).2.1, (h5 _).1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at c3
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at s3
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_bool] at c1 c2
    omega
  · intro b q1 q2 q3 v v' z z'
    have hκ : ∀ v : Fin (r + 1), Function.invFun ι (ι v) = v := Function.leftInverse_invFun hι
    have := pre_conn I S ωs a σ m h3 h4 (fun ω h => (h5 ω).2.2 h) (fun ω h d hd => (h6 ω h d).1 hd) h7 h8 h9
      (fun ω => b (Function.invFun ι ω)) (fun ω => q1 _) (fun ω h f d hd => by
        obtain ⟨w, rfl⟩ := (hI ω).1 h
        show b (Function.invFun ι (ι w)) _ = b (Function.invFun ι (ι w)) _
        rw [hκ]
        exact q2 w f d hd) (fun j f => by
        rw [← f1, ← f1, ← hvx, ← hvx]
        show b (Function.invFun ι (ι _)) _ = b (Function.invFun ι (ι _)) _
        rw [hκ, hκ]
        exact q3 j f) (ι v) (ι v') ((hI _).2 ⟨v, rfl⟩) ((hI _).2 ⟨v', rfl⟩) z z'
    simpa only [hκ] using this

theorem pre_main : Pre_Cut p := pre_of p (pre_delta p) (pre_asm p)
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
