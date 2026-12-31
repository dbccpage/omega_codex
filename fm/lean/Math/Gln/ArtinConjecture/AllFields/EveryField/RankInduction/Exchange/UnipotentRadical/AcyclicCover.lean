import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.SmoothCochainsDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Tori.Coboundary
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.SmoothCohomology
open Topology Filter Function _root_.ArtinAllFields.Ch
open Sh (IsSmoothRep)
open _root_.ArtinAllFields.Cx.StandardResolution₂ (LC)
open ArtinSoluble.Z.K (cob_map cob_cons cob_congr cob_add cob_sub)
variable {p k : ℕ} {R Q N V V' B : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [AddCommGroup N] [TopologicalSpace V] [MulAction Q V]
  [TopologicalSpace V'] [MulAction Q V'] [AddCommGroup B] [Module R B] {ν : AddChar N Q} {X X' Y Y' : Rep.{0} R Q}
open Kron.EulerLocalisation (D T ω)

variable (ν X) in
structure Disc (b : X → List N → B) : Prop where
  add : ∀ x y s, b (x + y) s = b x s + b y s
  smul : ∀ (r : R) x s, b (r • x) s = r • b x s
  nil : ∀ x, b x [] = 0
  inv : ∀ t x s, b (X.ρ (ν t) x) (s.map (t + ·)) = b x s

variable (ν X) in
def IsCoboundaryInExtension (η : X → List N → B) : Prop :=
  ∃ (C : Type) (_ : AddCommGroup C) (_ : Module R C) (ι : B →ₗ[R] C) (b : X → List N → C), Injective ι ∧ Disc ν X b ∧ ∀ x s, ι (η x s) = cob (b x) s

theorem dies_of_vanishing_on_cycles (θ : (sys ν X).Ch →ₗ[R] B) (z : ∀ w, d w = 0 → θ w = 0) : IsCoboundaryInExtension ν X fun x s => θ (Sys.of _ s x) := by
  let δ : Module.End R (sys ν X).Ch := ⟨⟨d, map_add _⟩, by simp⟩
  let S := LinearMap.range (θ.prod (-δ))
  have l := (sys ν X).isCo_of.lin
  refine ⟨_, inferInstance, inferInstance, S.mkQ ∘ₗ .inl R _ _, fun x s => (S.mkQ ∘ₗ .inr R _ _) (Sys.of _ s x), (injective_iff_map_eq_zero _).2 fun y e => ?_,
    ⟨fun x y s => by rw [(l s).add x trivial y trivial, map_add], fun r x s => by rw [(l s).smul r x trivial, map_smul], fun x => by rw [Sys.of_nil, map_zero],
      fun t x s => congrArg _ ((valid (ν := ν) (X := X)).of_act (.ofAdd t) trivial)⟩, fun x s => ?_⟩
  · obtain ⟨w, e⟩ := (Submodule.Quotient.mk_eq_zero S).1 e
    exact (congrArg Prod.fst e).symm.trans (z w (neg_eq_zero.1 (congrArg Prod.snd e)))
  · rw [← lin_cob, ← (valid (ν := ν) (X := X)).d_of trivial]
    exact (Submodule.Quotient.eq S).2 ⟨Sys.of _ s x, by simp [δ]⟩

theorem exists_germ [IsAddTorsionFree N] {Z : Type} [AddAction N Z] (c : Z → List N → B) (nil : ∀ z, c z [] = 0) (cl : ∀ z, D (c z) = 0)
    (eqv : ∀ (t : N) z, T t (c (t +ᵥ z)) = c z) (tori : ∀ z (ts : List N), (∀ t ∈ ts, t +ᵥ z = z) → ω 0 ts (c z) = 0) :
    ∃ b : Z → List N → Germ (atTop : Filter (Finset N)) B, ∀ z, b z [] = 0 ∧ (∀ s, Germ.const (c z s) = cob (b z) s) ∧
      ∀ (t : N) s, b (t +ᵥ z) (s.map (t + ·)) = b z s := by
  have ex (F : Finset N) (o : Quotient (AddAction.orbitRel N Z)) :
      ∃ b : Z → List N → B, ∀ z, ⟦z⟧ = o → b z [] = 0 ∧ D (b z) = c z ∧ ∀ t ∈ F, T t (b (t +ᵥ z)) = b z := by
    induction o using Quotient.ind with | _ o
    let π := QuotientAddGroup.mk' (AddAction.stabilizer N o)
    let e := AddAction.ofQuotientStabilizer N o
    have i : Injective e := AddAction.injective_ofQuotientStabilizer N o
    have he (t x) : t +ᵥ e x = e (π t + x) := by obtain ⟨x⟩ := x; exact vadd_vadd t x o
    obtain ⟨b, k⟩ := ArtinAllFields.Cx.Tori.exact_of_tori (N := N) (fr := id) (v := (0 : N)) (fun _ _ => rfl) (fun t f => ⟨1, by simp [f.eq_zero'], by simp⟩) π (fun x => c (e x))
      (fun _ => nil _) (fun _ => cl _) (fun t x => he t x ▸ eqv t _) (fun x ts m => tori _ ts fun t k => by rw [he, m t k, zero_add]) F
    refine ⟨Function.extend e b 0, fun z m => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, e x = z := let ⟨t, k⟩ := Quotient.exact m; ⟨π t, k⟩
    simpa only [he, i.extend_apply] using k x
  choose b n δ inv using ex
  refine ⟨fun z s => Germ.coeAddHom _ fun F => b F ⟦z⟧ z s, fun z => ⟨Germ.coe_eq.2 (.of_forall fun F => n F _ z rfl), fun s => ?_,
    fun t s => Germ.coe_eq.2 ((eventually_ge_atTop {t}).mono fun F m => ?_)⟩⟩
  · rw [← ArtinSoluble.Z.K.map_cob]
    exact Germ.coe_eq.2 (.of_forall fun F => by rw [ArtinSoluble.Z.K.cob_apply]; exact (congrFun (δ F _ z rfl) s).symm)
  · rw [show (⟦t +ᵥ z⟧ : Quotient (AddAction.orbitRel N Z)) = ⟦z⟧ from Quotient.sound ⟨t, rfl⟩]
    exact congrFun (inv F _ z rfl t (by simpa using m)) s

namespace IsRad
variable (h : IsRad p ν)
include h

theorem deep_pow (e : ℕ) {U} (m : U ∈ 𝓝 (1 : Q)) : ∃ U' ∈ 𝓝 (1 : Q), ∀ t, ν t ∈ U' → ∃ t', ν t' ∈ U ∧ p ^ e • t' = t := by
  induction e with
  | zero => exact ⟨U, m, by simp⟩
  | succ e ih =>
    obtain ⟨U', m, a⟩ := ih
    refine (h.deep U' m).imp fun _ => .imp_right fun b t k => ?_
    obtain ⟨t, k', rfl⟩ := b t k
    exact (a t k').imp fun _ => .imp_right fun k => by rw [pow_succ', mul_smul, k]

theorem exists_set (sm : IsSmoothRep X) (e : ℕ) : ∃ (Z : Type) (_ : MulAction Q Z) (v : Z → X), Surjective v ∧ ∀ z, (∀ q, v (q • z) = X.ρ q (v z)) ∧
    (∀ᶠ q : Q in 𝓝 1, q • z = z) ∧ ∀ t, ν t • z = z → ∃ t', X.ρ (ν t') (v z) = v z ∧ p ^ e • t' = t := by
  have := h.group
  choose U m dp using fun x => h.deep_pow e (sm x)
  choose J le using fun x => NonarchimedeanGroup.is_nonarchimedean _ (inter_mem (sm x) (m x))
  let v (z : Σ x, Q ⧸ (J x).toSubgroup) := X.ρ z.2.out z.1
  have hv (x) (g : Q) : v ⟨x, g⟩ = X.ρ g x := by
    obtain ⟨u, k⟩ := QuotientGroup.mk_out_eq_mul (J x).toSubgroup g
    simp [v, k, show X.ρ u x = x from (le x u.2).1]
  refine ⟨_, inferInstance, v, fun x => ⟨_, (hv x 1).trans (by simp)⟩, fun ⟨x, g⟩ => ?_⟩
  induction g using QuotientGroup.induction_on with | H g
  have fix (q : Q) : q • (⟨x, g⟩ : Σ x, Q ⧸ (J x).toSubgroup) = ⟨x, g⟩ ↔ g⁻¹ * q * g ∈ J x := by rw [eq_comm]; simp [QuotientGroup.eq, mul_assoc]
  simp only [fix]
  refine ⟨by simp [hv], Continuous.tendsto' (f := (g⁻¹ * · * g)) (by fun_prop) 1 1 (by simp) (J x).mem_nhds_one, fun t k => ?_⟩
  obtain ⟨u, a : X.ρ _ x = x, b⟩ := dp x (h.conj g⁻¹ t) (by simpa [h.ν_conj] using (le x k).2)
  refine ⟨h.conj g u, by simp [h.ν_conj, a, hv], h.inj ?_⟩
  rw [ν.map_nsmul_eq_pow, h.ν_conj, conj_pow, ← ν.map_nsmul_eq_pow, b, h.ν_conj]
  group

theorem exists_free (nil : IsNilpotent (p : R)) (sm : IsSmoothRep X) {η : X → List N → B} (c : Disc ν X η) (cl : ∀ x s, cob (η x) s = 0) (pos : ∀ x, η x [0] = 0) :
    ∃ (X' : Rep.{0} R Q) (f : X' →ₗ[R] X), Module.Projective R X' ∧ IsSmoothRep X' ∧ (∀ q x, f (X'.ρ q x) = X.ρ q (f x)) ∧ Surjective f ∧
      IsCoboundaryInExtension ν X' fun x => η (f x) := by
  obtain ⟨e, nil⟩ := nil
  obtain ⟨Z, _, v, su, k⟩ := h.exists_set sm e
  choose eqv fix dp using k
  have := h.free
  let _ : AddAction N Z := { vadd := (ν · • ·), zero_vadd z := show ν 0 • z = z by simp,
                             add_vadd a b z := show ν (a + b) • z = ν a • ν b • z by rw [ν.map_add_eq_mul, mul_smul] }
  obtain ⟨b, k⟩ := exists_germ (fun z => η (v z)) (fun _ => c.nil _) (fun _ => funext (cl _))
    (fun t z => funext fun s => (congrArg (η · _) (eqv z (ν t))).trans (c.inv t _ s)) (by
      rintro z (_ | ⟨t, ts⟩) m
      · exact pos _
      let L : AddSubgroup N := ⟨⟨⟨{t | X.ρ (ν t) (v z) = v z}, by simp +contextual [ν.map_add_eq_mul]⟩, by simp⟩,
        fun {t} a => by simpa [ν.map_neg_eq_inv] using congrArg (X.ρ (ν t)⁻¹) (Eq.symm a)⟩
      obtain ⟨u, a, rfl⟩ := dp z t (m t (.head _))
      rw [Kron.EulerLocalisation.ω_cons, ← natCast_zsmul, Kron.EulerLocalisation.ω_zsmul (L := L) 0
        ⟨funext (cl _), fun t a => funext fun s => (congrArg (η · _) (Eq.symm a)).trans (c.inv t _ s)⟩
        (fun t k => (eqv z _).symm.trans (congrArg v (m t (.tail _ k)))) a, ← Int.cast_smul_eq_zsmul R]
      simp [nil])
  have inv (z t s) : b (ν t • z) (List.map (t + ·) s) = b z s := (k z).2.2 t s
  let ρ : Representation R Q (Z →₀ R) := ⟨⟨fun q => Finsupp.lmapDomain R R (q • ·), by ext; simp⟩, fun _ _ => by ext; simp [mul_smul]⟩
  let ι : B →ₗ[R] Germ (atTop : Filter (Finset N)) B := ⟨⟨Germ.const, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨.of ρ, Finsupp.linearCombination R v, inferInstance, fun x => ((eventually_all_finset x.support).2 fun z _ => fix z).mono fun q a =>
    (Finsupp.mapDomain_congr a).trans Finsupp.mapDomain_id, by simp [ρ, Finsupp.apply_linearCombination, comp_def, eqv], Finsupp.linearCombination_surjective R su,
    _, inferInstance, inferInstance, ι, fun x s => Finsupp.linearCombination R (b · s) x, fun _ _ => Germ.const_inj.1,
    ⟨by simp, by simp, by simp [fun z => (k z).1, Finsupp.linearCombination_apply], by simp [ρ, comp_def, inv]⟩, fun x s => ?_⟩
  induction x using Finsupp.induction_linear with
  | zero => simp [show η 0 s = 0 by simpa using c.smul 0 0 s]
  | add x y a b => simp only [map_add, c.add, cob_add]; exact congrArg₂ _ a b
  | single z r =>
    simp only [Finsupp.linearCombination_single, c.smul, map_smul]
    exact (congrArg (r • ·) ((k z).2.1 s)).trans (lin_cob (LinearMap.lsmul R _ r) (b z) s)

end IsRad

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.SmoothCohomology
