import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.TransportOfPlaces

open Filter Topology

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.AdelicTransport

variable {E T T' C C' : Type} [CommRing E] [CommRing T] [CommRing T'] [CommRing C] [CommRing C'] [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace C] [TopologicalSpace C']
  {n : ℕ} {Φ : T ≃+* T'} {Ψ : C ≃+* C'} {e : T} {φ : Mat n T → C}

theorem continuous_matrix_transport (h : Iso Φ) : Continuous (M Φ : Mat n T → Mat n T') :=
  continuous_pi fun a => continuous_pi fun b => h.1.comp ((continuous_apply b).comp (continuous_apply a))

theorem cusp (h : Iso Φ) (k : Iso Ψ) (ι : E → T) (p : IsCusp ι φ) : IsCusp (fun x => Φ (ι x)) fun g : Mat n T' => Ψ (φ (M Φ.symm g)) where
  ne := by
    obtain ⟨g, a, b⟩ := p.ne
    refine ⟨M Φ g, (inv_M Φ).2 a, fun c => b (Ψ.injective ?_)⟩
    rw [s_M] at c
    exact c.trans (map_zero Ψ).symm
  cont := k.1.comp_continuousOn (p.cont.comp (((continuous_matrix_transport (symm h)).prodMap (continuous_matrix_transport (symm h))).continuousOn)
    fun _ c => (mul_one_iff Φ.symm).2 c)
  bdd := by
    obtain ⟨B, a, b⟩ := p.bdd
    exact ⟨Ψ '' B, a.image k.1, fun g c => ⟨_, b _ ((inv_M Φ.symm).2 c), rfl⟩⟩
  left := fun γ g a b => congrArg Ψ <| (congrArg φ ((M_mul Φ.symm _ g).symm.trans
    (congrArg (mul · (M Φ.symm g)) (s_M Φ fun a b => ι (γ a b))))).trans (p.left γ _ a ((inv_M Φ.symm).2 b))
  cusp := by
    intro j j0 jn g hg U hU
    have hV : Ψ ⁻¹' U ∈ 𝓝 (0 : C) := k.1.continuousAt.preimage_mem_nhds ((map_zero Ψ).symm ▸ hU)
    obtain ⟨r, c, u, a, b, d⟩ := p.cusp j j0 jn _ ((inv_M Φ.symm).2 hg) _ hV
    refine ⟨r, fun i => Ψ (c i), fun i => M Φ (u i), ?_, fun i => (uni_M Φ).2 (b i), fun y hy => ?_⟩
    · rw [sum_ofFn] at a ⊢
      exact (map_sum Ψ _ _).symm.trans ((congrArg Ψ a).trans (map_one Ψ))
    · have := d _ ((uni_M Φ.symm).2 hy)
      rw [sum_ofFn, Set.mem_preimage, map_sum] at this
      rw [sum_ofFn]
      refine Set.mem_of_eq_of_mem (Finset.sum_congr rfl fun i _ => ?_) this
      rw [← M_mul, ← M_mul, s_M]
      exact (map_mul Ψ _ _).symm

theorem sat (h : Iso Φ) (s : C) (α : Fin n → C) (p : IsSat e s φ α) : IsSat (Φ e) (Ψ s) (fun g : Mat n T' => Ψ (φ (M Φ.symm g))) fun i => Ψ (α i) where
  unr := (M_surj Φ).forall.2 fun k => (M_surj Φ).forall.2 fun g a b => by
    rw [M_mul, s_M, s_M, p.unr k g ((max h).1 a) ((inv_M Φ).1 b)]
  hecke := Φ.surjective.forall.2 fun ϖ a j j1 jn r x b => (M_surj Φ).forall.2 fun g c => by
    obtain ⟨x, rfl⟩ : ∃ y : Fin r → Mat n T, x = fun i => M Φ (y i) := ⟨fun i => M Φ.symm (x i), funext fun i => (M_s Φ _).symm⟩
    have d : (diagonalMatrix fun a : Fin n => if a.val < j then 1 + -Φ e + Φ ϖ else 1) = M Φ (diagonalMatrix fun a : Fin n => if a.val < j then 1 + -e + ϖ else 1) := by
      rw [matrixMap_dia]
      refine congrArg diagonalMatrix (funext fun a => ?_)
      split_ifs
      · exact ((map_add Φ _ ϖ).trans (congrArg (· + Φ ϖ) ((sub_eq Φ 1 e).symm.trans (congrArg (· + -Φ e) (map_one Φ))))).symm
      · exact (map_one Φ).symm
    have q := congrArg Ψ (p.hecke ϖ ((unif h).1 a) j j1 jn r x ((reps h).1 (d ▸ b)) g ((inv_M Φ).1 c))
    simp only [M_mul, s_M]
    rw [sum_ofFn, pow_eq, esym_ofFn] at q ⊢
    refine (map_sum Ψ _ _).symm.trans (q.trans ((map_mul Ψ _ _).trans (congrArg (· * Ψ (φ g)) ((map_mul Ψ _ _).trans ?_))))
    rw [map_pow, map_sum]
    simp only [map_prod]

theorem main : RamanujanBridge.St_tr := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h k => ⟨fun _ => small k, fun _ _ => place h, cusp h k, sat h⟩

end GeneralLinearForms.RamanujanBridge.AdelicTransport
