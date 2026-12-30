import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.UniformAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal.Pairing

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Seeds PartialClassEmbedding
open Far.Halves.Loom (IsCombination)
open Far.Halves.Large (Reflects)
open scoped Pointwise

theorem smul_move_eq {F : Type} [OpField F] {γ g : 𝔖} {J : Site ↪ Site} (h : ∀ t, γ (J t) = J (g t)) (x : F) : γ • moveHom J x = moveHom J (g • x) := by
  have e (g : 𝔖) (x : F) : g • x = QuaternionForms.move g.toEmbedding x := (move_eq _ (Nominal.lies x) fun _ _ => rfl).symm
  simp only [e, moveHom_apply, move_twice]; exact congrArg (QuaternionForms.move · x) (Function.Embedding.ext h)

variable {P k : Type} [Divisors P] {d : ℕ} {X : Model P d} (S : Pairing X) (V : Set S.U) (φ : X.self.Fn →ₒ X.self.Fn) (ψ : S.Φ →+* UltraPower X.F tripleUltrafilter)

structure IsPure : Prop where
  closed : Saturated (⊥ : Submodule S.Φᵐᵒᵖ S.U)
  smul (γ : 𝔖) (a) : ψ (γ • a) = γ • ψ a
  const (c) : φ (emb X.self.C _ c) ∈ Set.range (emb X.self.C X.self.Fn)
  out [NeZero d] {ι J : Type} [Fintype ι] [Fintype J] {Y j s} {c : ι → _} {v : J → S.U} : IsCombination (X := X) Y j s c → (∀ l, ∃ a, ∃ u ∈ V, S.x (φ (od a)) • u = v l) →
    Reflects (j.toRingHom.comp ψ) (fun i l => S.x (φ (ev (s i))) • v l) (fun i => emb _ _ (ev (ev (ev (c i))))) v

variable {S V φ ψ} [OpField k] [Consts k S.Φ]

def IsPure.cover (pure : S.IsPure V φ ψ) (plain : S.IsPlain k V) (M : MatrixSequenceModule X) [Module S.Φ M.N] [SMulCommClass S.Φ M.R M.N] (h : (convex P).Convex) (D : P → ℝ) {t : ℝ}
    (acts : ∀ a v, a • v = M.y (ψ a) v) (back : ∀ s, ψ (S.ι (φ s)) = raise s) (onto : Function.Surjective φ) (full : ∀ {Z}, M.Full Z → S.IsFull Z)
    (mem : ∀ {D s}, s ∈ secs X D → φ s ∈ secs X (t • D)) : M.Cover h := letI Q := S.product M.R M.N
  { V := Q.A
    u := (Module.toModuleEnd M.R Q.A).comp (S.x.toRingHom.comp (ev.comp φ.toRingHom))
    of Z a := Q.prod (S.lat (D + t • a.1)) Z
    mono _ _ l _ := Q.prod_mono le_rfl l
    lattice Z a b s m v x := Q.prod_mono (lat_mono (le_of_eq (by change t • (b.1 - a.1) + _ = _; module))) le_rfl (Q.map_lat (s := ev (φ s)) (smul_mem_sections₃ _ (mem m)) _ Z ⟨v, x, rfl⟩)
    odd := Q.mul '' {v | ∃ a, ∃ u ∈ V, S.x (φ (od a)) • u = v}
    turn g v z := AddMonoidHom.ext fun π => by
      obtain ⟨τ, left, right, fix⟩ := plain.turn (TestsBoundedBy.spare g)
      generalize TestsBoundedBy.spare (TestsBoundedBy.spare (TestsBoundedBy.spare g)) = γ at z right
      obtain ⟨χ, e⟩ : ∃ χ : S.U →ₗ[S.Φᵐᵒᵖ] S.Φ, ∀ u, π (τ u) = γ • χ u := ⟨⟨⟨fun u => γ⁻¹ • π (τ u), by simp⟩,
        fun c u => by simpa [smul_mul'] using congr(γ⁻¹ • π $(right c.unop u))⟩, fun _ => (smul_inv_smul ..).symm⟩
      refine z ⟨⟨fun x : _ →+ M.N => x χ, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ⟨⟨fun x : _ →+ M.N => x π, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ?_
      rintro _ ⟨_, ⟨a, u, m, rfl⟩, rfl⟩ s
      refine ⟨ψ (χ (S.x (ev (φ s)) • S.x (φ (od a)) • u)), LinearMap.ext (acts _), LinearMap.ext fun ξ => .trans ?_ ((acts _ ξ).trans (by rw [pure.smul]))⟩
      rw [← e, left, left, fix u m, ← map_smul S.x, ← map_smul S.x, ← map_smul φ,
        show TestsBoundedBy.spare g • ev (φ s) = ev (g • φ s) from smul_move_eq (by simp) _, ← map_smul φ,
        show TestsBoundedBy.spare g • od a = od ((1 : 𝔖) • a) from smul_move_eq (by simp) _, one_smul]; rfl
    const := by
      rintro _ ⟨_, ⟨a, u, m, rfl⟩, rfl⟩ c ξ
      obtain ⟨b, e⟩ := pure.const (ev c)
      refine (Q.smul_mul (S.x (ev (φ _))) ..).symm.trans ?_
      rw [← map_ev φ, smul_smul, (((commute_evenEmbedding_oddEmbedding ..).map φ).map S.x).eq, mul_smul, ← map_ev (emb X.self.C _), ← e, plain.agree, plain.y_smul _ u m, smul_comm, Q.mul_smul, acts, e,
        ← back]
      simp only [RingHom.comp_apply, OpHom.coe_toRingHom, map_ev]
    dense {Z} a whole := by
      refine (plain.gauge_le _ (B := .range od) (fun _ f => (exists_move_on TestsBoundedBy.odd f.countable).imp fun _ e a m => ⟨a, e a m⟩) (fun u => Z.map (Q.mul u))
        fun f u _ ⟨v, x, e⟩ => ⟨_, ⟨v, x, rfl⟩, (Q.smul_mul ..).symm.trans e⟩).trans (Gauge.mono_left _ (iSup₂_le fun _ part => ?_))
      obtain ⟨c, const, _, ⟨_, ⟨sec, b, rfl⟩, u, m, rfl⟩, rfl⟩ := plain.mem_part part
      obtain ⟨b, rfl⟩ := onto b
      refine le_iSup₂_of_le _ ⟨⟨S.x (od (φ b)) • u, ⟨b, u, m, by rw [map_oddEmbedding φ]⟩, rfl⟩, Submodule.map_le_iff_le_comap.2 fun _ => Q.mul_mem ⟨_, sec, u, plain.subset_seed m, rfl⟩⟩ ?_
      rintro _ ⟨v, x, rfl⟩; exact ⟨_, full whole c const v x, (Q.mul_smul ..).symm⟩
    injects {_ ι J _ _ Y j s c ρ} f ξ unit same zero := by
      choose v odd e using (f · |>.2)
      simp only [← e] at zero ⊢
      exact (pure.out unit odd).injects pure.closed (ρ := ρ) (mul := Q.mul) (fun a u ξ => (Q.mul_smul ..).trans (by rw [acts, ← same]; rfl))
        (fun π => ⟨⟨⟨fun x : _ →+ M.N => x π, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => (acts ..).trans (by rw [← same]; rfl)⟩)
        (.trans (by congr! 2; rw [Q.smul_mul, map_ev φ]; rfl) zero) }

end FormsAsCovers.Summit.Diagonal.Pairing
