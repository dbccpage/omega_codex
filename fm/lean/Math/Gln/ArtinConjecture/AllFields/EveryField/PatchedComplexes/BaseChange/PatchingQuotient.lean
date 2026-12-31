import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Patching
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedBaseChange.QuotientComplexes
open CategoryTheory Function
section
variable {A B B' M M' : Type} [CommRing A] [CommRing B] [CommRing B'] {φ : B →+* B'} [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B' M'] (su : Surjective φ)
include su

theorem univ_ker {f : M →ₛₗ[φ] M'} (U : Univ f) {r : ℕ} {g : Fin r → B} (e : RingHom.ker φ = .span (.range g)) {v} (z : f v = 0) : ∃ c : Fin r → M, ∑ k, g k • c k = v := by
  let E := RingHom.quotientKerEquivOfSurjective su
  let N : Submodule B M := RingHom.ker φ • ⊤
  let _ := Module.compHom (M ⧸ N) E.symm.toRingHom
  obtain ⟨G, h⟩ := U.lift (N := M ⧸ N) ⟨N.mkQ.1, fun a v => congrArg (· • N.mkQ v) (E.symm_apply_apply (Ideal.Quotient.mk _ a)).symm⟩
  refine Submodule.smul_induction_on ((Submodule.Quotient.mk_eq_zero N).1 ((h v).symm.trans (by rw [z, G.map_zero]))) (fun a m v _ => ?_) ?_
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (e.le m)
    exact ⟨(c · • v), by simp [Finset.sum_smul, smul_smul, mul_comm]⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp [Finset.sum_add_distrib]⟩

theorem exists_iso (x : B' →+* A) {Y Y'} (m : SemilinearChainMap₂ φ Y Y') {P P' : ArtinAllFields.OperatorCalculus.Cx A} {q : SemilinearChainMap₂ (x.comp φ) Y P} {q' : SemilinearChainMap₂ x Y' P'} (U : ∀ n, Univ (q.f n)) (U' : ∀ n, Univ (q'.f n))
    (u : B) (one : x (φ u) = 1) {r : ℕ} (g : Fin r → B) (z : ∀ k, φ (g k) = 0) (sj : ∀ n w, ∃ v, m.f n v = φ u • w)
    (ker : ∀ n v, m.f n v = 0 → ∃ c : Fin r → Y.X n, ∑ k, g k • c k = u • v) :
    ∃ c : P ≅ P', ∀ t t' τ τ', m.IsCommutingSemilinearSquare m t t' → q.IsCommutingSemilinearSquare q t τ → q'.IsCommutingSemilinearSquare q' t' τ' → τ ≫ c.hom = c.hom ≫ τ' := by
  obtain ⟨c, hc⟩ : ∃ c : P ⟶ P', ∀ n v, (c.f n).hom (q.f n v) = q'.f n (m.f n v) := by
    have : RingHomCompTriple φ x (x.comp φ) := ⟨rfl⟩
    choose c hc using fun n => (U n).lift ((q'.f n).comp (m.f n))
    exact ⟨⟨fun n => ModuleCat.ofHom (c n), fun i j _ => ModuleCat.hom_ext (LinearMap.ext ((U i).ext _ _ (by simp [hc, q.d, q'.d, m.d])))⟩, hc⟩
  suffices ∀ n, IsIso (c.f n) from
    have _ := HomologicalComplex.Hom.isIso_of_components c
    ⟨asIso c, fun t t' τ τ' a b e => HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext ((U n).ext _ _ (by simp [hc, a n, b n, e n])))⟩
  intro n
  choose L hL using sj n
  have k (v) {w} (e : m.f n v = φ u • w) : q.f n (L w) = q.f n v := by
    obtain ⟨c, e⟩ := ker n (L w - v) (by simp [hL, e])
    simpa [z, one, sub_eq_zero] using congrArg (q.f n) e.symm
  obtain ⟨d, hd⟩ := (U' n).lift (N := P.X n) ⟨⟨fun w => q.f n (L w), fun a b => (k (L a + L b) (by simp [hL])).trans (map_add ..)⟩,
    su.forall.2 fun a w => (k (a • L w) (by simp [hL, smul_comm (φ a) (φ u)])).trans ((q.f n).map_smulₛₗ ..)⟩
  exact ⟨ModuleCat.ofHom d, ModuleCat.hom_ext (LinearMap.ext ((U n).ext _ _ fun v => by simp [hc, hd, k _ ((m.f n).map_smulₛₗ u v), one])),
    ModuleCat.hom_ext (LinearMap.ext ((U' n).ext _ _ fun v => by simp [hc, hd, hL, one]))⟩
end

variable {I : Type} {B B' : I → Type} [∀ i, CommRing (B i)] [∀ i, CommRing (B' i)] {Y : ∀ i, ArtinAllFields.OperatorCalculus.Cx (B i)} {Y' : ∀ i, ArtinAllFields.OperatorCalculus.Cx (B' i)}

structure IsQuot (φ : ∀ i, B i →+* B' i) : Prop where
  surj : ∀ i, Surjective (φ i)
  ker : ∃ (r : ℕ) (g : Fin r → ∀ i, B i), ∀ i, RingHom.ker (φ i) = .span (.range (g · i))

open ArtinAllFields.OperatorCalculus (tens piMap) in
theorem IsQuot.pi {A : Type} [CommRing A] {κ : I → Type 1} {φ : ∀ i, B i →+* B' i} (Q : IsQuot φ) (x : (∀ i, B' i) →+* A) {𝓕 : Filter I} {top : ℤ}
    {t : ∀ n, κ n → (Y n ⟶ Y n)} {t' : ∀ n, κ n → (Y' n ⟶ Y' n)} (h : ∀ᶠ n in 𝓕, IsOver (φ n) top (Y n) (Y' n) (t n) (t' n)) (ae : ∀ a, (∀ᶠ n in 𝓕, a n = 0) → x a = 0) :
    ∃ c : (tens (x.comp (RingHom.pi fun i => (φ i).comp (Pi.evalRingHom _ i)))).cx.obj (ArtinAllFields.OperatorCalculus.pi Y) ≅ (tens x).cx.obj (ArtinAllFields.OperatorCalculus.pi Y'),
      ∀ T : ∀ n, κ n, (tens _).cx.map (piMap fun n => t n (T n)) ≫ c.hom = c.hom ≫ (tens x).cx.map (piMap fun n => t' n (T n)) := by
  have (n : I) : ∃ m : SemilinearChainMap₂ (φ n) (Y n) (Y' n), (IsOver (φ n) top (Y n) (Y' n) (t n) (t' n) → ∀ j, Univ (m.f j)) ∧ ∀ T, m.IsCommutingSemilinearSquare m (t n T) (t' n T) := by
    by_cases k : IsOver (φ n) top (Y n) (Y' n) (t n) (t' n)
    exacts [k.2.imp fun _ => And.imp_left fun h _ => h, ⟨⟨0, by simp⟩, k.elim, by simp [SemilinearChainMap₂.IsCommutingSemilinearSquare]⟩]
  choose m hm sq using this
  let ψ := RingHom.pi fun i => (φ i).comp (Pi.evalRingHom B i)
  let M : SemilinearChainMap₂ ψ (ArtinAllFields.OperatorCalculus.pi Y) (ArtinAllFields.OperatorCalculus.pi Y') := ⟨fun j => ⟨⟨fun v n => (m n).f j (v n), fun _ _ => funext fun n => ((m n).f j).map_add _ _⟩,
    fun r v => funext fun n => ((m n).f j).map_smulₛₗ (r n) (v n)⟩, fun i j v => funext fun n => (m n).d i j (v n)⟩
  obtain ⟨q, U, s⟩ := exists_tens (x.comp ψ) (ArtinAllFields.OperatorCalculus.pi Y)
  obtain ⟨q', U', s'⟩ := exists_tens x (ArtinAllFields.OperatorCalculus.pi Y')
  obtain ⟨r, g, e⟩ := Q.ker
  let u (n) : B n := if ∀ j, Univ ((m n).f j) then 1 else 0
  have sj (n j w) : ∃ v, (m n).f j v = φ n (u n) • w := by
    have : RingHomSurjective (φ n) := ⟨Q.surj n⟩
    unfold u; split_ifs with k
    exacts [LinearMap.mem_range.1 ((k j).mem _ (LinearMap.mem_range_self _) _), ⟨0, by simp⟩]
  have ker (n j v) (z : (m n).f j v = 0) : ∃ c : Fin r → (Y n).X j, ∑ k, g k n • c k = u n • v := by
    unfold u; split_ifs with k
    exacts [univ_ker (Q.surj n) (k j) (e n) (by rwa [one_smul]), ⟨0, by simp⟩]
  choose L hL using sj
  refine (exists_iso (φ := ψ) (.piMap Q.surj) x M U U' u ?_ g (fun k => funext fun n => (e n).ge (Ideal.subset_span ⟨k, rfl⟩))
    (fun j w => ⟨fun n => L n j (w n), funext fun n => hL n j (w n)⟩) fun j v z => ?_).imp fun c e T =>
      e (piMap fun n => t n (T n)) (piMap fun n => t' n (T n)) _ _ (fun j v => funext fun n => sq n (T n) j (v n)) (s _) (s' _)
  · rw [← x.map_one, ← sub_eq_zero, ← map_sub]
    exact ae _ (h.mono fun n h => by simp [ψ, u, hm n h])
  choose c hc using fun n => ker n j (v n) (congrFun z n)
  let t (k) : (ArtinAllFields.OperatorCalculus.pi Y).X j := fun n => c n k
  exact ⟨t, funext fun n => (Finset.sum_apply (M := fun i => (Y i).X j) n _ fun l => g l • t l).trans (hc n)⟩

end ArtinAllFields.EF.Sh.PatchedBaseChange.QuotientComplexes
