import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.Embedding
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.Etale

namespace ArthurParameters.Carrier.Germs
open RamanujanBound Variety
variable {k Z : Type} [Field k] [IsAlgClosed k] {P : Variety k} [P.Projective] {d : ℕ} {T : Z → Germ P d}

theorem IsTube.nonempty_model (p : ℕ) [Fact p.Prime] [CharP k p] (h : IsTube T) : Nonempty (Model T) := by
  classical
  obtain ⟨E, N⟩ := h.exists_normal p
  have := N.finite
  have := E.isDomain h
  have := E.integral h
  have etale := N.isEtale p h
  have lef := E.weakLefschetz_of_formal_algebraic h p etale fun g => by
    obtain ⟨S, span⟩ := Module.Finite.iff_fg.1 (h.finite g)
    choose t ne a ha e using fun f : S => N.algebraic (formal_le (span.le (Submodule.subset_span f.2)))
    refine ⟨∏ f, t f, by simp [Finset.prod_eq_zero_iff, ne], fun f hf => ?_⟩
    refine (Submodule.span_le (p := ((E.deg ((∏ f, t f).deg + g)).map E.val.toLinearMap).comap (.mulLeft k (E.val (∏ f, t f).val))).2
      (fun f m => ?_) (span.ge hf)).imp fun _ => .imp_right Eq.symm
    rw [← Finset.prod_erase_mul _ t (Finset.mem_univ ⟨f, m⟩)]
    exact ⟨_, E.X.mul_mem (Form.mem _) (ha ⟨f, m⟩) (add_assoc ..).symm, by simp [← e]⟩
  exact ⟨{
    X := E.X
    map := E.map
    bijective := Function.bijective_id
    irr_eq := rfl
    germ := E.germ
    germ_map z a := congrFun (E.val_ι a) z
    injective := E.injective h
    mem_of_germ {y z _} l m := ((etale z).flat m).elim fun _ h => (y.isPrime.mem_or_mem h.2).resolve_left (mt (@l _) h.1)
    formal := E.isFormal h p etale
    I := E.I
    mem_I _ := mem_vanishing.trans Set.forall_mem_range
    exists_pt m max := (E.exists_pt h m).imp fun _ => max.eq_of_ge
    closed := E.closed h
    dim_eq := h.nonempty.elim fun z => (etale z).dim_eq
    smooth _ m := (E.exists_pt h m).elim fun z => (etale z).smooth
    weakLef := lef }⟩

end ArthurParameters.Carrier.Germs
