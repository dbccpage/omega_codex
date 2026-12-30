import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.SheafTheory
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SheafSlices

noncomputable section

namespace FormsAsCovers.Infinity.True.Finite

open Tests Sheaves Finset

variable {X : Type} {Y : Space X} {S : Sheaves X} {Ω : Set X} {Q : S.Ob → Prop} {C : ℕ} {V : Submodule ℝ (X → ℝ)} {T : Sheaves Ω} {ι : T.Ob → S.Ob} {u D Z : X → ℝ}

variable (V Q ι) in
structure Inside : Prop where
  injective : Function.Injective ι
  range {M : S.Ob} : Q M ↔ ∃ N, ι N = M
  thick : S.IsThick Q
  ext {A B C : T.Ob} : S.Ext (ι A) (ι B) (ι C) ↔ T.Ext A B C
  mass (M : T.Ob) : S.mass (ι M) = T.mass M
  le : S.C ≤ T.C
  div : V ≤ S.Div
  twist {u : X → ℝ} : u ∈ V → ∀ M, ι (T.twist (on Ω u) M) = S.twist u (ι M)
  cone {D : X → ℝ} : D ∈ V → 0 ≤ D → ∀ M, ι (T.cone (on Ω D) M) = S.cone D (ι M)
  kills {D : X → ℝ} {M : T.Ob} : D ∈ V → 0 ≤ D → (T.Kills (on Ω D) M ↔ S.Kills D (ι M))
  nef {a : Ω → ℝ} : a ∈ T.Nef → ∃ u ∈ V, u ∈ S.Nef ∧ on Ω u = a
  eff {a : Ω → ℝ} : T.Eff a → ∃ D ∈ V, 0 ≤ D ∧ on Ω D = a

theorem Small.inside (s : Small Y S Ω Q C) : Inside Q s.V (T := s.sheaves) Subtype.val where
  injective := Subtype.val_injective
  range := ⟨fun q => ⟨⟨_, q⟩, rfl⟩, fun ⟨N, e⟩ => e ▸ N.2⟩
  thick := s.fin.toIsThick
  ext := .rfl
  mass _ := rfl
  le := s.fin.le
  div := s.div
  twist m M := s.twist_on m M.2
  cone m p M := s.cone_on m p M.2
  kills := s.kills_on
  nef := fun ⟨u, m, e⟩ => ⟨u, m.1, m.2.1, e⟩
  eff e := (s.exists_eff e).imp fun _ h => ⟨h.1, h.2.1.2, h.2.2⟩

theorem log_sub_mem (l : S.C ≤ C) (u) : S.log u - Polynomial.aeval (1 - S.shift (-u)) (.X * (exists_logPoly (2 * C)).choose) ∈ S.triv := by
  have k n (l : 2 * S.C ≤ n) := (exists_logPoly n).choose_spec (S.Ring ⧸ S.triv) (Ideal.Quotient.mkₐ ℝ _ (1 - S.shift (-u)))
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_of_pow_mem _ (pow_mem_triv _) l))
  have := neg_injective ((k _ le_rfl).symm.trans (k (2 * C) (by omega)))
  simp only [Polynomial.aeval_algHom_apply, ← map_mul] at this
  rw [map_mul, Polynomial.aeval_X]
  exact Ideal.Quotient.eq.1 this

namespace Inside

variable (h : Inside Q V ι) {χ : S.Ob → ℝ} {M : T.Ob}
include h

theorem mem (M) : Q (ι M) := h.range.2 ⟨M, rfl⟩

theorem liesOn (m : D ∈ V) (p : 0 ≤ D) : T.LiesOn (on Ω D) M ↔ S.LiesOn D (ι M) := exists_congr fun n => h.kills (V.smul_mem (n : ℝ) m) (smul_nonneg n.cast_nonneg p)

theorem isTest {P P' a} (t : S.IsTest P a χ) (l : ∀ M, P' M → P (ι M)) : T.IsTest P' a (χ ∘ ι) :=
  ⟨fun _ _ _ e a b c => t.1 (h.ext.2 e) (l _ a) (l _ b) (l _ c), t.2, fun m => h.mass _ ▸ t.3 (l _ m)⟩

theorem op {ζ : Poly X} (m : ζ ∈ MvPolynomial.supported ℝ {u | u ∈ V ∧ on Ω u ∈ T.Div}) (t : S.Additive Q χ) : S.op ζ χ ∘ ι = T.op (ζ.rename (on Ω)) (χ ∘ ι) := by
  induction m using Algebra.adjoin_induction generalizing χ with
  | algebraMap c => ext; simp
  | add _ _ _ _ a b => simp only [map_add, LinearMap.add_apply, ← a t, ← b t]; rfl
  | mul _ ξ _ _ a b => rw [op_mul, a (h.thick.additive_op t ξ), b t, ← op_mul, ← map_mul]
  | mem _ m =>
    obtain ⟨u, ⟨m, d⟩, rfl⟩ := m
    have one (χ : S.Ob → ℝ) : S.act (1 - S.shift (-u)) χ ∘ ι = T.act (1 - T.shift (-on Ω u)) (χ ∘ ι) := by
      ext M; simp [act_shift (neg_mem d), act_shift (h.div (neg_mem m)), ← h.twist (neg_mem m)]
    have all (q : Polynomial ℝ) : ∀ χ, S.act (q.aeval (1 - S.shift (-u))) χ ∘ ι = T.act (q.aeval (1 - T.shift (-on Ω u))) (χ ∘ ι) := by
      induction q using Polynomial.induction_on with intro χ
      | C c => simp only [Polynomial.aeval_C, AlgHom.commutes]; rfl
      | add _ _ a b => simp only [map_add, LinearMap.add_apply, ← a, ← b]; rfl
      | monomial n c a => rw [pow_succ, ← mul_assoc]; simp only [map_mul _ _ Polynomial.X, map_mul S.act, map_mul T.act, Module.End.mul_apply, a, Polynomial.aeval_X, one]
    rw [MvPolynomial.rename_X, op_X, op_X]
    refine .trans (funext fun M => ?_) ((all (.X * (exists_logPoly (2 * T.C)).choose) χ).trans (by rw [map_mul _ Polynomial.X, Polynomial.aeval_X]; rfl))
    simpa only [map_sub S.act, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, Function.comp_apply] using h.thick.act_triv (log_sub_mem h.le u) t (h.mem M)

theorem exists_div {a} (d : a ∈ T.Div) : ∃ u ∈ V, on Ω u = a := Submodule.span_le (p := V.map (on Ω)).2 (fun _ n => (h.nef n).imp fun _ k => ⟨k.1, k.2.2⟩) d

variable (mZ : Z ∈ V) (pZ : 0 ≤ Z) (all : ∀ M, S.LiesOn Z M → Q M)
include mZ pZ all

theorem flat (m : u ∈ V) (f : T.Flat (on Ω Z) (on Ω u)) : S.Flat Z u := ⟨h.div m, fun c => by
  obtain ⟨_, n, e⟩ := f.2 c
  obtain ⟨v, i, k, rfl⟩ := h.nef n
  refine ⟨v, k, fun M l => ?_⟩
  obtain ⟨N, rfl⟩ := h.range.1 (all M l)
  rw [← h.twist i, ← e N ((h.liesOn mZ pZ).2 l), ← h.twist (V.smul_mem c m), map_smul]⟩

theorem hasAngles (k : S.HasAngles Z) : T.HasAngles (on Ω Z) := fun _ _ a b => by
  obtain ⟨⟨D, m, p, rfl⟩, D', m', p', rfl⟩ := And.intro (h.eff a) (h.eff b)
  obtain ⟨𝒟, _, _, _, _, _, _, _, σ, 𝒜, s⟩ := k D D' ⟨h.div m, p⟩ ⟨h.div m', p'⟩
  choose q e using fun N => h.range.1 (all _ (𝒜.liesOn N))
  have kills {D N} (m : D ∈ V) (p : 0 ≤ D) : T.Kills (on Ω D) (q N) ↔ S.Kills D (𝒜.q N) := by rw [h.kills m p, e]
  have twist {u N N'} (m : u ∈ V) : q N' = T.twist (on Ω u) (q N) ↔ 𝒜.q N' = S.twist u (𝒜.q N) := by rw [← h.injective.eq_iff, h.twist m, e, e]
  have cone {D N N'} (m : D ∈ V) (p : 0 ≤ D) : q N' = T.cone (on Ω D) (q N) ↔ 𝒜.q N' = S.cone D (𝒜.q N) := by rw [← h.injective.eq_iff, h.cone m p, e, e]
  have both {N} := kills (N := N) (add_mem m m') (add_nonneg p p')
  refine ⟨𝒟, _, _, _, _, _, _, ‹_›, σ, ⟨q, by simp only [h.liesOn mZ pZ, 𝒜.range, ← e, h.injective.eq_iff, implies_true], by simp only [← h.ext, e, 𝒜.ext_iff, implies_true],
    𝒜.c, 𝒜.pos, by simpa only [← h.mass, e] using 𝒜.mass_le, by simpa only [← h.mass, e] using 𝒜.le_mass, fun f => ?_, fun d => ?_, fun f p => ?_⟩,
    fun k θ => (s.cuts (both.1 k) θ).imp both.2 both.2, fun b k => (s.image b (both.1 k)).imp fun _ => ?_⟩
  · obtain ⟨u, m, rfl⟩ := h.exists_div f.div
    exact fun t => 𝒜.turn (h.flat mZ pZ all m f) ((twist m).1 t)
  · obtain ⟨D, m, p, rfl⟩ := h.eff d
    exact fun k c => 𝒜.retract ⟨h.div m, p⟩ ((kills m p).1 k) ((cone m p).1 c)
  · obtain ⟨D, m, n, rfl⟩ := h.eff ⟨f.div, p⟩
    simpa only [kills m n] using 𝒜.kills_lo (h.flat mZ pZ all m f) n
  · simp only [HasImage, ← map_neg, twist (neg_mem m), cone m p, kills m p, kills m' p', imp_self]

end Inside

end FormsAsCovers.Infinity.True.Finite
