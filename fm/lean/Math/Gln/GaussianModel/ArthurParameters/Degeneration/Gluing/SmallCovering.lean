import Gln.GaussianModel.ArthurParameters.Degeneration.Gluing.Covering

namespace ArthurParameters.Cut.Glue
open RamanujanBound Variety Carrier
variable {k : Type} [Field k] {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {T : Bool → Cone k} {𝒦 : Carrier C T}

theorem small_of_move [IsNoetherianRing X.A] (h : ∀ y w, ∃ γ, ∀ x ∈ C.Z, x ≤ y → x ≤ w → (C.move x y)⁻¹ * C.move x w = γ) : C.Small := by
  refine ⟨fun y γ => ⟨⟨{p | ∃ x ∈ C.Z, x ≤ y ∧ x ≤ p.1 ∧ p.2 = γ * ((C.move x y)⁻¹ * C.move x p.1)}, fun ⟨_, z, _, l, _⟩ => mem_zeros_of_le z l, ?_, ?_, ?_⟩,
    fun x z l δ e => ⟨x, z, l, le_rfl, by simp [← e, C.move_self z]⟩⟩⟩
  · obtain ⟨t, e⟩ := exists_finset_generic (isClosed_zeros C.I)
    convert (t.finite_toSet.sep (· ≤ y)).isClosed_biUnion fun x _ => isClosed_Ici (a := x)
    ext w
    rw [Set.mem_iUnion₂]
    exact ⟨fun ⟨_, x, z, a, b, _⟩ => let ⟨u, m, l⟩ := (e x).1 z; ⟨u, ⟨m, l.trans a⟩, l.trans b⟩, fun ⟨x, m, l⟩ => ⟨γ * ((C.move x y)⁻¹ * C.move x w), x, (e x).2 ⟨x, m.1, le_rfl⟩, m.2, l, rfl⟩⟩
  · rintro w w' δ ⟨x, z, a, b, e : δ = _⟩ l
    exact ⟨x, z, a, b.trans l, by simp only [e, mul_assoc, C.move_mul z b l]⟩
  rintro w δ δ' ⟨x, z, a, b, e⟩ ⟨x', z', a', b', e'⟩
  obtain ⟨_, h⟩ := h y w
  exact e.trans ((congrArg _ ((h x z a b).trans (h x' z' a' b').symm)).trans e'.symm)

instance (R : 𝒦.Rees) [G : Fact R.Good] [X.Integral] [S : C.Small] : (covering R).Small := by
  refine small_of_move fun y w => ?_
  simp only [covering_Z]
  suffices ∀ x ∈ R.Z, x ≤ y → x ≤ w → ∀ x' ∈ R.Z, x' ≤ y → x' ≤ w → (move R x y)⁻¹ * move R x w = (move R x' y)⁻¹ * move R x' w by
    by_cases! h : ∃ x ∈ R.Z, x ≤ y ∧ x ≤ w
    exacts [h.elim fun x h => ⟨_, fun x' z a b => this x' z a b x h.1 h.2.1 h.2.2⟩, ⟨1, fun x z a b => (h x z a b).elim⟩]
  intro x z a b x' z' a' b'
  have near {x y c} (z : x ∈ R.Z) (o : Off R x) (l : x ≤ y) (m : y ∈ R.D c) : base R x ∈ C.Z ∩ lowerClosure (𝒦.chart c.2).core := ⟨o.mem_Z z, G.out.meets o.over l m⟩
  have le {x y} (o : Off R y) (l : x ≤ y) : base R x ≤ base R y := over_le (o.mono l).over o.over l
  have key {y w c} (m : y ∈ R.D c) (a : x ≤ y) (b : x ≤ w) (a' : x' ≤ y) (b' : x' ≤ w) : (move R x y)⁻¹ * move R x w = (move R x' y)⁻¹ * move R x' w := by
    simp only [move_of_mem m]
    by_cases! o : ∃ d, w ∈ R.D d; swap
    · simp only [Off.move o, sheet_of_over (Off.mono o b).over, sheet_of_over (Off.mono o b').over]
      exact 𝒦.star _ (near z (.mono o b) a m) (near z' (.mono o b') a' m) (le o b) (le o b')
    obtain ⟨d, m'⟩ := o
    simp only [move_of_mem m']
    obtain rfl | n := eq_or_ne c d
    · simp
    have o {x} (a : x ≤ y) (b : x ≤ w) := off_of_le a m fun h => n (G.out.apart (b h) m')
    obtain ⟨_, h⟩ := 𝒦.pair c.2 d.2
    simp only [sheet_of_over (o a b).over, sheet_of_over (o a' b').over]
    rw [h _ ⟨near z (o a b) a m, (near z (o a b) b m').2⟩, h _ ⟨near z' (o a' b') a' m, (near z' (o a' b') b' m').2⟩]
  by_cases! o : ∃ c, y ∈ R.D c
  · exact key o.choose_spec a b a' b'
  by_cases! o' : ∃ c, w ∈ R.D c
  · simpa using congrArg (·⁻¹) (key o'.choose_spec b a b' a')
  obtain ⟨P, h⟩ := S.out (base R y) 1
  simp only [Off.move o, Off.move o']
  exact P.unique (P.spec (h _ ((Off.mono o a).mem_Z z) (le o a) _ (inv_mul_cancel _)) (le o' b))
    (P.spec (h _ ((Off.mono o a').mem_Z z') (le o a') _ (inv_mul_cancel _)) (le o' b'))

end ArthurParameters.Cut.Glue
