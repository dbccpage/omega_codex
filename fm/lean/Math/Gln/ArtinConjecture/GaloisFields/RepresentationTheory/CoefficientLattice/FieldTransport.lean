import Gln.ArtinConjecture.GaloisFields.Lattices.CoefficientLattices.LatticeIsomorphism
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.FixedFieldOfComplex
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.CoefficientLatticeFieldTransport

open Cardinal in
variable (p : ℕ) [Fact p.Prime] in
theorem exists_iso : Nonempty (ℂ_[p] ≃+* ℂ) := by
  have le {D X : Type} [MetricSpace X] {f : D → X} (h : DenseRange f) (k : #D ≤ 𝔠) : #X ≤ 𝔠 := by
    choose s a b using fun x => mem_closure_iff_seq_limit.1 (h x)
    choose d e using a
    refine (mk_le_of_injective (f := d) fun x y c => tendsto_nhds_unique (b x) ((b y).congr fun n => by rw [← e, ← e, c])).trans ?_
    simpa using power_le_power_right (c := ℵ₀) k
  have : #ℂ_[p] = 𝔠 := le_antisymm (le (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)) ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans
    (max_le (le (Padic.denseRange_ratCast p) (mk_le_aleph0.trans aleph0_le_continuum)) aleph0_le_continuum)))
    (continuum_le_cardinal_of_nontriviallyNormedField _)
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (this ▸ aleph0_lt_continuum) (Cardinal.eq.1 (by rw [this, mk_complex]))

variable {p : ℕ} [Fact p.Prime]

def tr {N d : ℕ} (s : ℂ_[p] ≃+* ℂ) (ξ : GL (Fin N) ℂ_[p] →* Matrix (Fin d) (Fin d) ℂ_[p]) :
    GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ :=
  (s.toRingHom.mapMatrix : Matrix (Fin d) (Fin d) ℂ_[p] →+* Matrix (Fin d) (Fin d) ℂ).toMonoidHom.comp
    (ξ.comp (GeneralLinearGroup.map s.symm.toRingHom))

theorem tr_apply {N d : ℕ} (s : ℂ_[p] ≃+* ℂ) (ξ : GL (Fin N) ℂ_[p] →* Matrix (Fin d) (Fin d) ℂ_[p]) (g : GL (Fin N) ℂ) :
    tr s ξ g = (ξ (GeneralLinearGroup.map s.symm.toRingHom g)).map s := rfl

theorem map_map_gl {N : ℕ} (s : ℂ_[p] ≃+* ℂ) (g : GL (Fin N) ℂ_[p]) :
    GeneralLinearGroup.map s.symm.toRingHom (GeneralLinearGroup.map s.toRingHom g) = g := by
  ext i j; simp

theorem isHW_tr_of_isHW {N d : ℕ} (s : ℂ_[p] ≃+* ℂ) {a : Fin N → ℤ} {ξ : GL (Fin N) ℂ_[p] →* Matrix (Fin d) (Fin d) ℂ_[p]}
    (h : ArtinGalois.Z.IsHighestWeightRep₂ a ξ) : DefiniteUnitaryGroup.IsHighestWeightRep a (tr s ξ) := by
  obtain ⟨⟨m, P, hP⟩, hirr, v, hv0, hv⟩ := h
  have hvec : ∀ (g : GL (Fin N) ℂ_[p]) (u : Fin d → ℂ_[p]),
      (fun i => s ((ξ g *ᵥ u) i)) = tr s ξ (GeneralLinearGroup.map s.toRingHom g) *ᵥ (fun i => s (u i)) := by
    intro g u
    funext i
    rw [tr_apply, map_map_gl]
    exact RingHom.map_mulVec s.toRingHom (ξ g) u i
  refine ⟨⟨m, fun i j => MvPolynomial.map s.toRingHom (P i j), fun g i j => ?_⟩, ⟨?_, fun W hW => ?_⟩,
    fun i => s (v i), ?_, fun b hb => ?_⟩
  · have e := congrArg s (hP (GeneralLinearGroup.map s.symm.toRingHom g) i j)
    have hd : s (GeneralLinearGroup.map s.symm.toRingHom g).val.det = g.val.det := by
      rw [show s ((GeneralLinearGroup.map s.symm.toRingHom g).val.det) =
        s.toRingHom ((GeneralLinearGroup.map s.symm.toRingHom g).val.det) from rfl, RingHom.map_det]
      congr 1
      ext x y; simp
    rw [map_mul, map_pow, hd] at e
    rw [tr_apply, Matrix.map_apply, e, MvPolynomial.eval_map]
    rw [show s (MvPolynomial.eval (fun x => (GeneralLinearGroup.map s.symm.toRingHom g).val x.1 x.2) (P i j)) =
      s.toRingHom (MvPolynomial.eval₂ (RingHom.id _) (fun x => (GeneralLinearGroup.map s.symm.toRingHom g).val x.1 x.2) (P i j))
      from rfl, MvPolynomial.eval₂_comp_left]
    congr 1
    ext; simp
  · rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; exact absurd (funext fun i => i.elim0) hv0
    · exact hd
  · let W' : Submodule ℂ_[p] (Fin d → ℂ_[p]) :=
      { carrier := {u | (fun i => s (u i)) ∈ W}
        add_mem' := fun {x y} hx hy => by
          show (fun i => s (x i + y i)) ∈ W
          simp only [map_add]
          exact W.add_mem hx hy
        zero_mem' := by
          show (fun i => s ((0 : Fin d → ℂ_[p]) i)) ∈ W
          simp only [Pi.zero_apply, map_zero]
          exact W.zero_mem
        smul_mem' := fun c x hx => by
          show (fun i => s (c * x i)) ∈ W
          simp only [map_mul]
          exact W.smul_mem (s c) hx }
    have mem : ∀ u, u ∈ W' ↔ (fun i => s (u i)) ∈ W := fun u => Iff.rfl
    have hs : ∀ w : Fin d → ℂ, (fun i => s ((fun i => s.symm (w i)) i)) = w := fun w => by funext i; simp
    rcases hirr W' (fun g u hu => by rw [mem, hvec]; exact hW _ _ hu) with h0 | h1
    · left
      refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
      have : (fun i => s.symm (w i)) ∈ W' := by rw [mem, hs]; exact hw
      rw [h0, Submodule.mem_bot] at this
      rw [← hs w, this]; funext i; simp
    · right
      refine (Submodule.eq_top_iff').2 fun w => ?_
      have : (fun i => s.symm (w i)) ∈ W' := by rw [h1]; exact Submodule.mem_top
      rwa [mem, hs] at this
  · intro h0
    apply hv0
    funext i
    have := congrFun h0 i
    simpa using this
  · have hb' : (GeneralLinearGroup.map s.symm.toRingHom b).val.BlockTriangular id := by
      intro i j hij
      show s.symm (b.val i j) = 0
      rw [hb hij, map_zero]
    have e := hvec (GeneralLinearGroup.map s.symm.toRingHom b) v
    have hbb : GeneralLinearGroup.map s.toRingHom (GeneralLinearGroup.map s.symm.toRingHom b) = b := by
      ext i j; simp
    rw [hbb, hv _ hb'] at e
    rw [← e]
    funext i
    simp [map_prod, map_zpow₀]

end ArtinGaloisProofs.CoefficientLatticeFieldTransport
