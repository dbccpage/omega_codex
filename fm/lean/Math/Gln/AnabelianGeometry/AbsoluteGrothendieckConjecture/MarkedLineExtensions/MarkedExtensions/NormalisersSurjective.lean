import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.ProfiniteNormalisers

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k}

theorem chi_dvd {σ : AbsGaloisGroup₂ k} {M N a : ℕ} (h : Chi σ N a) (hd : M ∣ N) : Chi σ M a := by
  obtain ⟨c, rfl⟩ := hd
  exact fun ζ hζ => h ζ (by rw [pow_mul, hζ, one_pow])

theorem chi_eq [CharZero k] {σ : AbsGaloisGroup₂ k} {M : ℕ+} {a b : ℕ} (ha : Chi σ M a) (hb : Chi σ M b) :
    (a : ZMod M) = b := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Kb k) (M : ℕ)
  have h := (ha ζ hζ.pow_eq_one).symm.trans (hb ζ hζ.pow_eq_one)
  have hf : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨M, M.pos, hζ.pow_eq_one⟩
  rw [hf.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h

variable [CompactSpace E] [TotallyDisconnectedSpace E] {n : ℕ} {x : Fin n → E}

theorem exists_mem_cusp_normalizer_map_eq (hs : Function.Surjective pr) (hk : IsCyclotomicMarking pr x) (σ : AbsGaloisGroup₂ k) (c : Fin n) :
    ∃ e ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x c) : Set E), pr e = σ := by
  obtain ⟨e, rfl⟩ := hs σ
  obtain ⟨f, hf, h⟩ := hk e c
  refine ⟨f * e, nz_of_conj (isClosed_closedCyclic _) (conj_mem_closedCyclic_of_conj_generator_mem (mem_of_mod (isClosed_closedCyclic _) fun N hN hO => ?_)), ?_⟩
  · have : Finite (E ⧸ N) := Subgroup.quotient_finite_of_isOpen N hO
    obtain ⟨a, ha⟩ := gr_chi (pr e) ⟨N.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩
    exact ⟨_, Subgroup.pow_mem _ (self_mem_closedCyclic _) a, h N hN hO a ha⟩
  · rw [map_mul, (MonoidHom.mem_ker).1 hf, one_mul]

theorem character_conj_cusp_eq_cyclotomic_mul [CharZero k] (hx : ∀ c : Fin n, x c ∈ pr.ker) (hk : IsCyclotomicMarking pr x) (M : ℕ+) (l : E → ZMod M)
    (hl : IsCharacterModOn pr.ker M l) (e : E) (c : Fin n) (a : ℕ) (ha : Chi (pr e) M a) :
    l (e * x c * e⁻¹) = a * l (x c) := by
  obtain ⟨f, hf, h⟩ := hk e c
  obtain ⟨N, hN, hO, hl0⟩ := exists_open_normal_character_eq_zero hl
  have : Finite (E ⧸ N) := Subgroup.quotient_finite_of_isOpen N hO
  obtain ⟨b, hb⟩ := gr_chi (pr e) (⟨N.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩ * M)
  have h1 := h N hN hO b (chi_dvd hb (Dvd.intro (M : ℕ) rfl))
  have h2 : (a : ZMod M) = b := chi_eq ha (chi_dvd hb (Dvd.intro_left N.index rfl))
  have hn : pr.ker.Normal := inferInstance
  have m1 : e * x c * e⁻¹ ∈ pr.ker := hn.conj_mem _ (hx c) e
  have m2 : (x c ^ b)⁻¹ ∈ pr.ker := pr.ker.inv_mem (pr.ker.pow_mem (hx c) b)
  have e1 : (f * e) * x c * (f * e)⁻¹ = f * (e * x c * e⁻¹) * f⁻¹ := by group
  rw [e1] at h1
  have h3 := hl0 _ (pr.ker.mul_mem (hn.conj_mem _ m1 f) m2) h1
  rw [hl.2 _ (hn.conj_mem _ m1 f) _ m2, characterModOn_conj_eq hl hf m1, characterModOn_inv hl (pr.ker.pow_mem (hx c) b),
    characterModOn_pow hl (hx c)] at h3
  rw [h2]
  exact add_neg_eq_zero.1 h3

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
