import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Measure
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.DeterminantForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.FreeAction
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.Homomorphisms
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Join
open Z Mix Filter Ultra
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {K : LimitField p} {T : Set (Place p)}
open Iwasawa

theorem completedUnramifiedIntegers_mono {E F : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] F] (le : E ≤ F) : Rec.CompletedUnramifiedIntegers p E ≤ Rec.CompletedUnramifiedIntegers p F :=
  inf_le_inf_right _ (closure_mono (Subring.closure_mono fun _ => Or.imp_left fun ⟨τ, a, e⟩ => by
    obtain ⟨s, rfl⟩ := Rec.emb_surjective E τ
    exact ⟨Rec.emb F s, ⟨a, le a.2⟩, e⟩))

theorem wtUnit_prod {ι : Type} [Fintype ι] {u : (GQ → ℤ) → ℂ_[p]} {v : ι → (GQ → ℤ) → ℂ_[p]} (hu : IsWtUnit u) (hv : ∀ i, IsWtUnit (v i)) :
    IsWtUnit fun k => u k * ∏ i, v i k := ⟨by simp [hu.norm, fun i => (hv i).norm], fun k l => by
  rw [mul_mul_mul_comm, hu.add, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => (hv i).add k l, Finset.prod_mul_distrib, mul_mul_mul_comm]⟩

theorem dvd_den {ι κ A : Type} [Fintype ι] [Fintype κ] [CommRing A] (d : κ → A) (j : ι → κ) (N : ι → ℕ) : ∏ i, d (j i) ^ N i ∣ (∏ j, d j) ^ (∑ i, N i + 1) := by
  rw [pow_succ, ← Finset.prod_pow_eq_pow_sum]
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ _)) _).mul_right _

set_option maxHeartbeats 800000 in
theorem hasZeta {𝒜} (rich : Aux.Rich K 𝒜) (h : IsFlip t star) (hK : t.Over K) (fixed : IsFixedField K.toSubgroup) {fr : Frame t K} (z : P.Roots p) {L : MixedPrime fr → Leg p}
    (hL : ∀ i, (L i).IsAt t star (fixedGrp K) i.g) {R u} (hu : IsWtUnit u) (gl : IsGlobal t star MixedPrime.g L z (fixedGrp K) R u) :
    ∃ u T₀, (∃ Q, Aux.IsAux K (pPlaces p) 𝒜 Q ∧ T₀ = pPlaces p ∪ Q) ∧ ∀ (W : Type) [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W],
      (∀ c : ℕ → R, ∃ b, HasLim (fun m => (c m : ℂ_[p])) (algebraMap W (𝕌 p) b)) →
      (∀ i, ∀ c ∈ Rec.CompletedUnramifiedIntegers p (L i).K, ∃ b, algebraMap W (𝕌 p) b = algebraMap ℂ_[p] _ c) → fr.HasZeta z W u T₀ := by
  have ht := good h
  have le : fixedGrp K ≤ t.k := fun x h => by simpa using hK _ h
  obtain ⟨mem, all, enum⟩ := frame_spec (fr := fr) (star := star) fixed ht le
  choose ok c y v lin hv step using fun i => exists_local (hL i) ht h.2.choose.seven_le z (enum i _ (hL i)).1 (enum i _ (hL i)).2
  obtain ⟨T₀, isAux, lev, deep, free⟩ := Flip.exists_ret rich h hK fixed mem (MixedPrime.inj fixed) hL
  refine ⟨_, T₀, isAux, fun W _ _ _ _ _ _ _ hR hW => ⟨wtUnit_prod hu hv, lev, deep, fun a b hab => ?_⟩⟩
  have : ∀ i : MixedPrime fr, ∃ (j : Fin fr.n) (r s : (L i).K.fixingSubgroup), a j = decAt B i.base r ∧ b j = decAt B i.base s := (frameIndex_surjective fr).forall.2 fun j =>
    let ⟨_, e⟩ := exists_back fixed (hL (ix fr j)) (place_eq j); ⟨j, _, _, e ⟨a j, (hab j).1, (a j).2⟩, e ⟨b j, (hab j).2, (b j).2⟩⟩
  choose j r s hr hs using this
  choose N n H α coc fam rel using fun i => lin i ((L i).A.gal (r i)) ((L i).A.gal (s i))
  refine ⟨∑ i, N i + 1, Nat.succ_pos _, fun T hT sub => ?_⟩
  have : IsFiniteZpModule p (Cl K.toSubgroup T) := ArtinSoluble.C.Lev.zpFinite hT.toIsPrimeSet
  have : ∀ i : MixedPrime fr, ∃ inc : (L i).𝒢 →ₜ* Cl K.toSubgroup T, ∀ s, inc ((L i).A.gal s) = toCl _ T ⟨B.dec i.g s, ((hL i).field s).1 s.2⟩ := fun i =>
    ((L i).A.gal_univ _ ((toCl K.toSubgroup T).comp ⟨((B.dec i.g).toMonoidHom.comp (Subgroup.subtype _)).codRestrict K.toSubgroup fun s => ((hL i).field s).1 s.2,
      ((map_continuous (B.dec i.g)).comp continuous_subtype_val).subtype_mk _⟩)).imp fun _ => DFunLike.congr_fun
  choose inc hi using this
  obtain ⟨ret, r1, r0⟩ := free T hT sub inc hi
  obtain ⟨θ, hθ⟩ := exists_theta z hL hi ht hK fixed hT gl hR hW ret r1 r0 fam
  choose F form vF using fun l : ∀ i, Fin (n i) => exists_form (W := W) fixed hT z hL hi fun i => coc i (l i)
  let d := fun j => (of W (toCl _ T (a j)) - 1) * (of W (toCl _ T (b j)) - algebraMap W _ (algebraMap ℤ_[p] W (ArtinSoluble.eps p (b j))))
  obtain ⟨q, hq⟩ := dvd_den d j N
  obtain ⟨X, hX, vX⟩ := isForm_sum (fun l => q * ((∏ i, of W (inc i (y i))) * θ l)) form
  rw [show fr.den W a b T = ∏ j, d j from rfl]
  refine ⟨X, hX, fun χ k S χ' w hχ cr sq st d0 mono => ?_⟩
  obtain ⟨ψ, eψ⟩ := PointsOnArcs.descend hχ
  obtain ⟨loc, has⟩ := has_of_seq z hL hi sq eψ
  have isEv : Flip.IsEv ψ (ev T W χ) := (toCl_surjective _ _).forall.2 fun x => by rw [hχ.ev_of hT, eψ]; rfl
  have evC : ∀ i x, ev T W χ (of W (inc i x)) = algebraMap ℂ_[p] _ (Rec.Char.toC (ψ.comp (inc i)) x) := fun _ _ => isEv _
  have pro : ∀ x, ‖(ψ x).1 - 1‖ < 1 := (toCl_surjective _ _).forall.2 fun x => eψ x ▸ hχ.pro x
  choose f f1 f2 using fun i => exists_algPt (inc i) (ev T W χ) (ψ.comp (inc i)) (fun _ => pro _) fun _ => isEv _
  have el : ∀ (i : MixedPrime fr) (x : (L i).K.fixingSubgroup), i.loc χ x = ψ (inc i ((L i).A.gal x)) := fun i x => by rw [hi, ← toClassGroup_decAt fixed (hL i), eψ]; rfl
  have nt : ∀ i : MixedPrime fr, ∃ x ≠ 0, Rec.smooth (Rec.Char.on (ψ.comp (inc i)) (L i).A.art) (localWeights₂ B i.g (L i) k) x ≠ 1 := (frameIndex_surjective fr).forall.2 fun j => by
    refine by_contra fun n => n ((has _).ne fun e => mono e j ⟨(L (ix fr j)).K, inferInstance, localWeights₂ B (ix fr j).g (L (ix fr j)) k, (H_eq (i := ix fr j) fixed (hL (ix fr j))).symm, fun U x hx => ?_⟩)
    push Not at n
    rw [← eq_of_div_eq_one (n _ U.ne), on_eq _ _ U.ne, ← (L _).A.symbol U x hx]
    exact congrArg (fun x : (Qp p)ˣ => algebraMap _ ℂ_[p] x.1) (el (ix fr j) x)
  obtain ⟨δ, hδ⟩ : ∃ δ : MixedPrime fr → ℂ_[p], ∀ i, (Rec.Char.toC (ψ.comp (inc i)) ((L i).A.gal (r i)) - 1) *
    (Rec.Char.toC (ψ.comp (inc i)) ((L i).A.gal (s i)) - (L i).A.eps.toC ((L i).A.gal (s i))) = δ i := ⟨_, fun _ => rfl⟩
  have ed : ∀ i, ev T W χ (d (j i)) = algebraMap ℂ_[p] _ (δ i) := fun i => by
    have : ofZp p (ArtinSoluble.eps p (b (j i))) = algebraMap ℂ_[p] _ ((L i).A.eps.toC ((L i).A.gal (s i))) := by
      rw [hs, decAt, map_mul, map_mul, map_inv, inv_mul_cancel_comm, eps_toC_gal B 1]; rfl
    simp only [d, ← hδ, map_mul, map_sub, map_one]
    rw [AlgHom.commutes, Coef.zp, this, toCl_decAt fixed (hL i) _ (hr i), toCl_decAt fixed (hL i) _ (hs i), ← hi, ← hi, evC, evC]
  have δ0 : ∀ i, δ i ≠ 0 := fun i e => d0 (by
    rw [map_pow, map_prod, Finset.prod_eq_zero (Finset.mem_univ (j i)) (by rw [ed, e, map_zero]), zero_pow (Nat.succ_ne_zero _)])
  have ne := fun i => (mul_ne_zero_iff.1 ((hδ i).trans_ne (δ0 i))).imp sub_ne_zero.1 sub_ne_zero.1
  replace step := fun i => step i _ k (has i) cr (nt i)
  have lim := hθ hχ cr sq eψ _ _ fun i => rel i (ψ.comp (inc i)) (i.loc χ) (f i) _ (el i) (f2 i)
    (fun e => (ne i).1 ((congrArg (fun x : (Qp p)ˣ => algebraMap _ ℂ_[p] x.1) e).trans (map_one _)))
    (fun e => (ne i).2 (congrArg (fun x : (Qp p)ˣ => algebraMap _ ℂ_[p] x.1) e)) ((has i).crit (hL i) cr) (step i).1
  simp only [hδ, Finset.prod_mul_distrib] at lim
  have D0 : ∏ i, δ i ^ N i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (δ0 i)
  rw [hq, mul_comm _ q, map_mul] at d0 ⊢
  refine (congrArg (HasLim _) ?_).mpr (((HasLim.const ((∏ i, Rec.Char.toC (ψ.comp (inc i)) (y i)) / ∏ i, δ i ^ N i)).mul lim).congr ?_)
  · simp only [vX, fun l => vF l χ w f hχ st f1, map_mul, mul_assoc, ← Finset.mul_sum, map_div₀, map_prod, map_pow, ed, evC]
    rw [mul_div_mul_left _ _ (left_ne_zero_of_mul d0), mul_div_right_comm]
  filter_upwards [ev_isLev fixed hT sq.level, sq.alg, loc] with m hS al lc
  have md := isMod (le.trans ht.le_E) star
  have e := prod_steps (V := fun I => t.val (fixedGrp K) (S m) I (χ' m)) (fun i : MixedPrime fr => B.char_inducedPlace i.g) (MixedPrime.inj fixed) md.finT (md.sub.trans hS.above) hS
    fun i => (step i).2 _ _ hS al.1 al.2 (lc i)
  rw [all, conn_eq h, Finset.prod_mul_distrib, Finset.prod_div_distrib] at e
  rw [← Fintype.prod_fiberwise (ix fr)]
  simp only [toAbsoluteGalois_dec_mul_base, show ∀ (i : MixedPrime fr) (j : i.Fib), ix fr j = i from fun _ j => j.2]
  rw [← mul_assoc, ← mul_assoc (_ / _), div_mul_cancel₀ _ D0]
  linear_combination u k * e

end ArtinSoluble.C.Zeta.Flip.Join
