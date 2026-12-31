import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.ClassGroupTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.HolomorphyDeformation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.HolomorphyChart
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.Point
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Point V 𝔏 ι) {N L : Subgroup (𝔾 p)} {S : Set (Place p)} {χ : 𝔾 p → Cˣ}

theorem hol (hχ : P.Twist N S χ) (hL : P.Ok L) (le : N ≤ L) (κ : Type) [Fintype κ] (y : 𝔾 p → κ → ℤ_[p]) (hy : IsHom L S y) (r : ℝ) (hr : r < 1) :
    ∃ Φ : ∀ θ : Disc p C κ, P.E.pre.Deform L (tw y θ),
      (∀ θ ∈ Chars.ball C .univ r, ∀ θ' ∈ Chars.ball C .univ r, (∀ s : P.E.pre.S, SameAt L s (tw y θ) (tw y θ')) → (Φ θ).loc = (Φ θ').loc) ∧
      (∀ ψ, Toral N S (pPlaces p) ψ → ∀ x, Inv N x → P.z N S (χ * ψ) ((Φ 1).pt x) = P.z N S (χ * ψ) x) ∧
      ∀ x, Inv N x → Chars.Approx (Chars.ball C .univ r) fun θ => P.z N S (χ * tw y θ) ((Φ θ).pt x) := by
  obtain ⟨N, rfl⟩ := P.exists_field hχ.ok
  obtain ⟨L, rfl⟩ := P.exists_field hL
  have := P.isOver hχ.ok
  have := Fact.mk hχ.level
  have hp : p ≠ 2 := by have := P.seven_le; omega
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have i₀ : Fin D.basic.N := ⟨0, Nat.succ_pos _⟩
  have : Nonempty (Multivectors.Slot D.basic.N fun v : D.B.PrimesAboveP N => v.K) := ((mem_E₀_iff (B := D.B) N ⟨1, i₀⟩).1 (one_mem _)).nonempty
  obtain ⟨b, χ₀, is⟩ := P.exists_is hχ
  obtain ⟨π, hπ⟩ := exists_cl_hom (L := N) ⟨fun a h b k => hy.add a (le h) b (le k), hy.cont.mono le, fun w h g k l => hy.unr w h g k (le l)⟩
  have e (θ : Disc p C κ) (g : N.toSubgroup) : tw y θ g = θ.comp π (toCl _ S g) := congrArg θ (hπ g)
  have tor (ψ) (h : Toral N.toSubgroup S (pPlaces p) ψ) :
      ∃ χ₁ : Chars (Cl N.toSubgroup S) C, P.z N.toSubgroup S (χ * ψ) = P.form hχ.ok b χ₁ ∧ P.blk hχ.ok b χ₁ = P.blk hχ.ok b (χ₀ * (1 : Disc p C κ).comp π) := by
    obtain ⟨ψ₀, h1, h2⟩ := exists_cl_toral D.B h
    exact ⟨_, P.z_eq hχ.ok (is.mul h1), HolomorphyAverages.blk_eq _ _ χ₀ ψ₀ π fun v => h2 v (D.B.place_mem _)⟩
  simp only [fun θ => P.z_eq hχ.ok (is.mul (e θ))]
  by_cases good : ∀ v, Multivectors.Good (P.blk hχ.ok b (χ₀ * (1 : Disc p C κ).comp π) v)
  all_goals have ch (θ : Disc p C κ) : IsChar L.toSubgroup (tw y θ) := fun a h b k => by simp [tw, hy.add a h b k]
  swap
  · obtain ⟨_, _, -, h⟩ := HolomorphyAverages.exists_spread L P.E
    choose Φ hΦ using fun θ => h _ 0 (ch θ) (by simp)
    have z (θ x) (χ₁ : Chars (Cl N.toSubgroup S) C) : P.form hχ.ok b χ₁ ((Φ θ).pt x) = 0 := by
      rw [show (Φ θ).pt x = 0 from funext fun r => (hΦ θ r _).trans (by simp), form, map_zero, MultilinearMap.map_zero, ite_self]
    refine ⟨Φ, fun _ _ _ _ _ => by ext; rw [hΦ, hΦ], fun ψ h x _ => ?_, fun x _ => by simp only [z]; exact .const 0⟩
    obtain ⟨χ₁, h1, h2⟩ := tor ψ h
    rw [h1, z, form, if_neg (by rwa [h2])]
  let R (θ θ' : Disc p C κ) := ∀ g t, D.B.dec g t ∈ L → tw y θ (D.B.dec g t) = tw y θ' (D.B.dec g t)
  obtain ⟨U, aff, one, sub⟩ : ∃ U : Set (Disc p C κ), Chars.Affinoid U ∧ 1 ∈ U ∧ Chars.ball C .univ r ⊆ U :=
    ⟨_, Chars.affinoid_ball (p := p) (max_lt hr one_pos), fun _ _ => by simp, Chars.ball_mono le_sup_left⟩
  obtain ⟨M, mono, ext, g, g1, g2, g3, g4⟩ := HolomorphyAverages.exists_chart ((P.mv hχ.ok b).analytic S (P.mv_wide hχ b)) hp χ₀ π
    (δ := fun θ => P.blk hχ.ok b (χ₀ * θ.comp π)) (fun _ => rfl) aff one good R fun θ θ' h v u =>
      (e θ (D.B.loc N v.emb (art _ u))).symm.trans ((h _ _ (le (D.B.loc N v.emb (art _ u)).2)).trans (e θ' (D.B.loc N v.emb (art _ u))))
  have data : HolomorphyAverages.Data P.E L M U 1 R χ (tw y) fun θ => P.blk hχ.ok b (χ₀ * θ.comp π) :=
    ⟨le, P.le hL, ⟨1, one⟩, fun _ => rfl, ch, fun g t m => ⟨mono _ fun _ _ h => h g t m, fun _ _ h => h g t m⟩,
      fun θ => P.isBlk_blk hχ.ok (is.mul (e θ)), fun v i x => ext v i x fun δ => P.E.inc v.emb i δ⟩
  obtain ⟨Φ, h1, h2⟩ := data.exists_deform g
  choose s s1 s2 using h2
  refine ⟨Φ, fun θ m θ' m' h => ?_, fun ψ h x _ => ?_, fun x _ => ((g4 (s x) fun a => (s1 x a).1).mono sub).congr fun θ _ => ?_⟩
  · have k : R θ θ' := fun g t m => h ⟨D.B.place g, D.B.place_mem _, i₀⟩ _ m (Site.ext (by
      simpa [D.B.place_mul] using (D.B.place_eq_iff (a := g * (D.B.dec g t)⁻¹) (g := g)).2 ⟨t⁻¹, by simp [D.B.dec_apply]⟩) rfl)
    exact h1 θ θ' k (g2 θ (sub m) θ' (sub m') k)
  · obtain ⟨χ₁, h1, h2⟩ := tor ψ h
    have k : P.E.pos (P.blk hχ.ok b χ₁) ((Φ 1).pt x) = P.E.pos _ x := by
      rw [h2, s2, g1]; exact funext fun a => (one_smul C _).trans (s1 x a).2
    rw [h1, form, form, k]
  · rw [form, s2]
    split_ifs with k
    · rfl
    · exact MultilinearMap.map_coord_zero _ (Classical.arbitrary _) (by rw [not_not.1 (mt (g3 θ) k), zero_smul])

end ArtinSoluble.L.Purity₂.Mod.Point
