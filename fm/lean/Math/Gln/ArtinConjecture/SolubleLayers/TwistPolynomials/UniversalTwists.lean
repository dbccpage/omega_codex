import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Domination
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Ramification
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
namespace Ctx
theorem exists_taut (C : Ctx D) {T : Type} [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T] (γ : L.toSubgroup →ₜ* T) :
    ∃ j χ, C.IsTaut L γ j χ := by
  classical
  obtain ⟨R₀, s, -⟩ := C.integral 0 isIntegral_zero
  obtain ⟨θ, gen⟩ := CharacterDominance.exists_genericOver (C := C) T s
  obtain ⟨R₁, j, -, -, G⟩ := gen ∅ (by simp)
  obtain ⟨k, hk⟩ : ∃ k : Iwasawa C.X.Λ T →ₐ[C.X.Λ] C.O, ∀ x, k x = j (Iwasawa.mapCoeff T (algebraMap _ R₁) x) :=
    ⟨⟨j.comp (Iwasawa.mapCoeff T (algebraMap _ R₁)), by simp [G.alg]⟩, fun _ => rfl⟩
  have ko : ∀ t, k (Iwasawa.of _ t) = θ t := by simp [hk, G.eq]
  have key : ∀ (I : Ideal C.O) x, k x ∈ I → x ∈ (I.comap (algebraMap C.X.Λ _)).map (algebraMap _ _) := fun I x m => by
    rw [hk] at m
    have := G.gauss I _ m
    rw [Iwasawa.mapCoeff_mapCoeff, ← RingHom.mem_ker, Iwasawa.ker_mapCoeff _ (IsNoetherian.noetherian _)] at this
    rw [← RingHom.comap_ker, ← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_comap, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at this
    exact this
  have conv : ∀ (f : Iwasawa C.X.Λ T →ₐ[C.X.Λ] C.O) (I : Ideal C.O), (I.comap (algebraMap C.X.Λ _)).map (algebraMap _ _) ≤ I.comap f := fun f I =>
    Ideal.map_le_iff_le_comap.2 fun a m => by simpa using m
  refine ⟨k, fun g => if l : g ∈ L then θ (γ ⟨g, l⟩) else 1, G.small.imp fun _ s => ⟨s.1, fun x => by rw [hk]; exact s.2 _⟩, (injective_iff_map_eq_zero _).2 fun x z => ?_, fun x => ?_,
    fun f x => Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 (conv f (.span {k x}) (key (.span {k x}) x (Ideal.mem_span_singleton_self _)))), fun s hs => ?_, fun g => by rw [ko]; simp only [dif_pos (show (g : 𝔾 p) ∈ L from g.2)]⟩
  · have := key ⊥ x (Ideal.mem_bot.2 z)
    rwa [Ideal.comap_bot_of_injective _ C.injective, Ideal.map_bot, Ideal.mem_bot] at this
  · have : RingHom.ker (Ideal.Quotient.mk C.X.𝔓) = (RingHom.ker C.red).comap (algebraMap C.X.Λ _) := Ideal.mk_ker.trans (Ideal.ext fun a => (C.red_algebraMap a).symm)
    rw [SliceRing.gaussPrime, Iwasawa.ker_mapCoeff _ (IsNoetherian.noetherian _), this]
    exact ⟨fun z => key _ x (RingHom.mem_ker.2 z), fun m => RingHom.mem_ker.1 (Ideal.mem_comap.1 (conv k (RingHom.ker C.red) m))⟩
  · obtain ⟨R₂, j, -, h⟩ := gen s hs
    exact ⟨R₂, j, bot_le, by rw [funext ko]; exact h⟩

theorem exists_modulus (hL : IsFld D L) (hw : Lines D L w c) (pr : ∀ i, ¬ D.Good (w i)) (h : C.Passes L χ' w) (hZ : IsCStablePrimeSet D L Z)
    (sp : ∀ v ∈ Z, (v ∈ pPlaces p ∨ v.IsDeep L) ∧ ¬ Inert D L v ∧ ∀ i, v ∉ (w i).prime L) :
    ∃ S, DeepLevel D L S ∧ Z ⊆ S ∧ (∀ v ∈ S, ¬ Inert D L v) ∧ (∀ i, w i ∉ S) ∧ (C.IsGood L χ' → ∀ v ∈ S, v ∈ pPlaces p ∨ D.Good v ∨ v ∈ Z) ∧
      (∀ v ∈ S, v ∉ pPlaces p → ∃ g : L.toSubgroup, ↑g ∈ v.D ∧ toTor L.toSubgroup D.c S g ≠ 1) ∧
      ∀ S', IsLevel L S' → (∀ v ∈ S', v ∈ S ∨ D.Good v) →
      ∀ (T : Type) [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T] (γ : Cl L.toSubgroup S' →ₜ* T) j χ,
        C.IsTaut L (γ.comp (toCl L.toSubgroup S')) j χ → (∀ i, ∀ g ∈ (w i).D, γ (cl L S' g) = 1) →
        (∀ a : Cl L.toSubgroup S →ₜ* Multiplicative ℤ_[p], (∀ i, ∀ g ∈ (w i).D, a (cl L S g) = 1) →
          (C.Anti L χ' → ∀ g ∈ L, a (cl L S (D.c * g * D.c⁻¹)) = (a (cl L S g))⁻¹) →
          ∃ l : T →ₜ* Multiplicative ℤ_[p], ∀ g ∈ L, l (γ (cl L S' g)) = a (cl L S g)) →
        C.Passes L χ w ∧ (∀ v, v ∈ S ∨ D.Good v → C.Moves L χ v) ∧ C.Dominates L (primesOf L (Set.range w)) χ χ' := by
  have hK := hL.reached.le_K
  have hW := hw.cSet hL
  have th := CharacterDominance.through_primes hK h.twist.1 h.through
  have wm : ∀ i, w i ∈ primesOf L (Set.range w) := fun i => ⟨_, ⟨i, rfl⟩, Place.mem_prime_self _ _⟩
  have ng : ∀ v ∈ primesOf L (Set.range w), ¬ D.Good v := by rintro _ ⟨_, ⟨i, rfl⟩, g, l, rfl⟩; exact mt (D.good_smul (D.K_le_F (hK l))).1 (pr i)
  obtain ⟨S, hS, pS, zS, rS, ok, gd⟩ : ∃ S, IsCStablePrimeSet D L S ∧ D.pR ⊆ S ∧ Z ⊆ S ∧ (∀ v ∉ S, C.Unr L χ' v) ∧
      (∀ v ∈ S, (v ∉ pPlaces p → v.IsDeep L) ∧ ¬ Inert D L v ∧ v ∉ primesOf L (Set.range w)) ∧ (C.IsGood L χ' → ∀ v ∈ S, v ∉ pPlaces p → ¬ D.Good v → v ∈ Z) := by
    refine ⟨_, CharacterDominance.cSet_union (CharacterDominance.isCStablePrimeSet_pR hL) (CharacterDominance.cSet_union hZ (CharacterDominance.cSet_sym hL (CharacterDominance.ram_primeSet (.inl h.twist.1)))), fun _ => .inl, fun _ m => .inr (.inl m),
      fun v => Not.imp_symm fun n => .inr (.inr (.inl n)), ?_, fun gd => ?_⟩ <;> rintro v (m | m | m | m)
    · exact ⟨fun n => (D.isGoodModulus_basePlaces.deep v m n).mono hK, not_inert hK (m.imp id D.R_good), fun x => CharacterDominance.line_notMem (th v x).line m⟩
    · exact ⟨(sp v m).1.resolve_left, (sp v m).2.1, by rintro ⟨_, ⟨i, rfl⟩, x⟩; exact (sp v m).2.2 i x⟩
    · exact ⟨fun n => (h.twist.deep n).resolve_left m, mt (h.twist.unr v) m, fun x => m (th v x).unr⟩
    · exact ⟨fun n => by simpa [mul_smul] using (((h.twist.deep (by simpa)).resolve_left m).conj (Fld.nm_c_of_isFld hL)).smul (L.toSubgroup.inv_mem (CharacterDominance.cc hL)),
        fun i => m (h.twist.unr _ (CharacterDominance.inert_c_smul hL i)), fun x => m (th _ (hW.cStable v x)).unr⟩
    · exact fun n b => (b (D.R_good (m.resolve_left n))).elim
    · exact fun _ _ => m
    · exact fun n b => (m (gd v n b)).elim
    · exact fun n b => (m (gd _ (by simpa) (mt (D.good_smul D.c_mem_F).1 b))).elim
  have one : C.IsTwist L 1 := by simpa using h.twist.zpow 0
  obtain ⟨Q, hQ, ax, mv, pt⟩ := CharacterDominance.master (χ := fun _ : Unit => χ') (C.Anti L χ') hL hW hS one (fun _ => h.twist) (fun _ => h.reg.nondeg) (fun _ => rS)
    (fun _ v m => CharacterDominance.agree_of_through hK h.twist.1 one.1 (th v m) ⟨(th v m).line, (th v m).unram, fun _ _ _ => rfl, by
      obtain ⟨q, g, l, rfl⟩ := (th v m).line.kind.resolve_right fun k => ng v m k.1
      simp [C.root_smul (probe_line_and_inert q .K).1 g l, C.root_testPrime]⟩) (fun a => ⟨fun _ _ => by simp, fun _ => a⟩) hS.finite
  have sg : ∀ v ∈ S ∪ Q, v ∈ S ∨ D.Good v := fun v => Or.imp id fun m => (ax v m).2.2.1
  have ni : ∀ v, v ∈ S ∨ D.Good v → ¬ Inert D L v := fun v m => m.elim (fun m => (ok v m).2.1) fun m => not_inert hK (.inr m)
  have sub : pPlaces p ∪ Q ⊆ S ∪ Q := Set.union_subset_union_left _ fun _ m => pS (.inl m)
  have mv : ∀ anti v, v ∈ S ∨ D.Good v → ∃ a, CharacterDominance.Kind D L anti (pPlaces p ∪ Q) (primesOf L (Set.range w)) a ∧ ∃ g ∈ v.D ⊓ L, a g ≠ 0 := by
    rintro an v (m | m)
    · exact (mv an v m (ok v m).2.2 (ok v m).2.1).imp fun a k => ⟨k.1.mono Set.subset_union_right le_rfl, k.2⟩
    · exact (CharacterDominance.good_kind an hK m).imp fun a k => ⟨k.1.mono Set.subset_union_left fun x m => ⟨(th x m).line.deep.1.not_mem_pPlaces, ng x m⟩, k.2⟩
  have hU := CharacterDominance.cSet_union hS hQ
  refine ⟨S ∪ Q, ⟨⟨hU.1, fun _ m => sub (.inl m)⟩, fun _ m => .inl (pS (.inr m)), hU.2, fun v m n => m.elim (fun m => (ok v m).1 n) fun m => (ax v m).2.1⟩,
    fun _ m => .inl (zS m), fun v m => ni v (sg v m), fun i m => (sg _ m).elim (fun m => (ok _ m).2.2 (wm i)) (ng _ (wm i)),
    fun g v m => or_iff_not_imp_left.2 fun n => or_iff_not_imp_left.2 fun b => gd g v ((sg v m).resolve_right b) n b, fun v m _ => ?_, ?_⟩
  · obtain ⟨a, k, g, d, n⟩ := mv True v (sg v m)
    exact ⟨⟨g, d.2⟩, d.1, fun e => n (toTor_eq_one.1 e (fun g => a g) ⟨k.cont, fun g h => k.mul g g.2 h h.2, fun x n g i => k.unr x (fun m => n (sub m)) g i g.2,
      fun g h e => by rw [e, k.anti trivial g g.2]⟩)⟩
  intro S' hS' sg' T _ _ _ _ γ j χ ta tr fac
  have k := CharacterDominance.hom_cl hS'.finite γ
  have G : CharacterDominance.Gen L (fun g => γ (cl L S' g)) 1 χ := ⟨k, ⊥, (Units.map j.toMonoidHom).comp (Iwasawa.univChar _ _), ta.generic, fun _ _ => one_mem _,
    fun g l => by rw [Pi.one_apply, one_mul, cl_of_mem l]; exact Units.ext (ta.eq ⟨g, l⟩)⟩
  have has : ∀ a, CharacterDominance.Kind D L (C.Anti L χ') (S ∪ Q) (primesOf L (Set.range w)) a → CharacterDominance.Has L (fun g => γ (cl L S' g)) a := fun a k => by
    obtain ⟨f, e⟩ := (k.1.toHom hU.finite).lift k.unr
    obtain ⟨l, hl⟩ := fac f (fun i g d => by by_cases l : g ∈ L; exacts [(e g l).trans (k.triv _ (wm i) g d l), by simp [cl, l]])
      fun an g l => by rw [e g l, e _ (hL.conj_mem g l), k.anti an g l]; rfl
    exact ⟨l, fun g m => (hl g m).trans (e g m)⟩
  have ram : ∀ v : Place p, ¬ CharacterDominance.Triv L (fun g => γ (cl L S' g)) v.I → v ∈ S ∨ D.Good v := fun v n =>
    (sg' v (by_contra fun m => n fun g i _ => by simp [cl_eq_one_of_mem_I m i])).elim (sg v) .inr
  have dm := G.dominates (W := primesOf L (Set.range w)) (pt has ()) (by
      rintro _ ⟨_, ⟨i, rfl⟩, x, l : x ∈ L, rfl⟩ g d m
      exact (k.mul.conj (inv_mem l) m).symm.trans (tr i _ (by rwa [inv_inv, ← Place.mem_D_smul])))
    h.twist.1 (CharacterDominance.bdd_subset hU.finite sub) (fun v m n => (ax v (m.resolve_left fun x => n (.inl x))).2.2.2 ())
    fun v n => .inr ((mv (C.Anti L χ') v (ram v n)).imp fun a k => ⟨k.1.1, has a (k.1.mono sub le_rfl), k.2⟩)
  obtain ⟨r, t, -⟩ := dm.simple le_rfl h.reg fun i => ⟨wm i, h.through i⟩
  exact ⟨⟨G.isTwist one fun v i => by_contra fun n => ni v (ram v n) i, r, t⟩,
    fun v m => (mv (C.Anti L χ') v (m.elim (sg v) .inr)).elim fun a k => G.moves ((has a (k.1.mono sub le_rfl)).not_triv k.2), dm⟩
end Ctx
end ArtinSoluble.G
