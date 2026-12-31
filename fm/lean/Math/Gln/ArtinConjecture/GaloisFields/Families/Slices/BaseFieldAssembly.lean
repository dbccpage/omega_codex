import Gln.ArtinConjecture.GaloisFields.Families.Slices.LimitRingAlgebra
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SlicePointFormSelection

theorem assemble {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {A : Type} [CommRing A]
    (X : Family B L A) (star : Bool) (S' T' : ℕ → Set QPlace) {G' : ℕ → ArtinGalois.Z.Geo B star ∅}
    (tow : ∀ m, ArtinGalois.ZZ.Tower (G' m)) (hmod : ∀ᶠ m in (NatHyperfilter : Filter ℕ), (G' m).S = S' m ∧ (G' m).T = T' m)
    {E : ℕ → Type} [∀ m, CommRing (E m)] (P : ∀ m, (E m →+* ℂ_[p]) → Form → Prop)
    (κ : ℕ → ℕ) (hκm : ∀ᶠ m in (NatHyperfilter : Filter ℕ), κ m = m)
    (ιf : ∀ m, (tow (κ m)).Lim →+* E (κ m)) (hfin : ∀ m, (ιf m).Finite)
    (hP : ∀ m Yn π', P (κ m) Yn π' → ∃ j, ∃ y' : ((tow (κ m)).D j).R →+* ℂ_[p],
      ∃ ev : ArtinGalois.Z.WittExtendedSubring (G' (κ m)).O ⊗[(G' (κ m)).O] ((tow (κ m)).D j).R →+* ℂ_[p],
        ((tow (κ m)).D j).OccursInComplex (RingHom.id _) y' π' ∧ (∀ o r, ev (o ⊗ₜ r) = o * y' r) ∧
        ∀ a : (tow (κ m)).Lim, Yn (ιf m a) = ev (a.1 j))
    (hH : ∀ m, ∀ v ∉ (G' (κ m)).S, ∀ k, ∃ h : E (κ m), ∀ Yn π', P (κ m) Yn π' → Yn h = (π'.H B.ι v).coeff k)
    (nF : ℕ → ℕ) (ΛF : ∀ m, Fin (nF m + 1) → Type) [∀ m i, CommRing (ΛF m i)] [∀ m i, IsDomain (ΛF m i)]
    [∀ m i, IsIntegrallyClosed (ΛF m i)] (q : ∀ m, E (κ m) ≃+* ∀ i, ΛF m i)
    (hD : ∀ m i (a : ΛF m i), (∀ Y : ΛF m i →+* ℂ_[p], (∃ π', P (κ m) (toE (q m) i Y) π') → Y a = 0) → a = 0)
    (YnX : ∀ x, x ∈ X.pts → ∀ n, E n →+* ℂ_[p])
    (hYn : ∀ x (hx : x ∈ X.pts), ∀ᶠ m in (NatHyperfilter : Filter ℕ), (∃ π', P m (YnX x hx m) π') ∧
      ∀ π', P m (YnX x hx m) π' → ArtinGalois.ZZ.Same π' (X.π x m))
    (hF5 : ∀ f : ∀ n, E n, ∃ b : A, ∀ x (hx : x ∈ X.pts), HasLim (fun n => YnX x hx n (f n)) (x b)) :
    Nonempty (ArtinGalois.ZZ.Slices X star S' T') := by
  let Hm : ∀ m, Fin (nF m + 1) → ArtinGalois.ZZ.Hida (tow (κ m)) := fun m i =>
    mkHida (tow (κ m)) (ιf m) (q m) i (P (κ m)) (hP m) (hD m i) (hfin m) (hH m)
  choose iF gF hF using fun m x (hx : x ∈ X.pts) => pi_factor ((YnX x hx (κ m)).comp (q m).symm.toRingHom)
  obtain ⟨sel, hsel⟩ : ∃ sel : ∀ m (x : A →+* Ultra ℂ_[p]), Σ i, (ΛF m i →+* ℂ_[p]),
      ∀ m x (hx : x ∈ X.pts), sel m x = ⟨iF m x hx, gF m x hx⟩ := by
    classical
    exact ⟨fun m x => if hx : x ∈ X.pts then ⟨iF m x hx, gF m x hx⟩ else
      ⟨0, (ex_pt (q m) 0 (P (κ m)) (hD m 0)).choose⟩, fun m x hx => dif_pos hx⟩
  have htoE : ∀ m x (hx : x ∈ X.pts), toE (q m) (iF m x hx) (gF m x hx) = YnX x hx (κ m) := fun m x hx => by
    refine RingHom.ext fun e => ?_
    have := RingHom.congr_fun (hF m x hx) ((q m) e)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply, Pi.evalRingHom_apply] at this
    simp only [toE, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      Pi.evalRingHom_apply]
    exact this.symm
  refine ⟨{
      G := fun m => G' (κ m)
      tow := fun m => tow (κ m)
      n := nF
      H := Hm
      i := fun x m => (sel m x).1
      pt := fun x m => (sel m x).2
      mod := ?_
      mem := ?_
      f5 := ?_ }⟩
  · filter_upwards [hmod, hκm] with m hm hk
    rw [hk]; exact hm
  · intro x hx
    filter_upwards [hYn x hx, hκm] with m hm hk
    have key : ∀ k, k = m → (∃ π', P k (YnX x hx k) π') ∧
        ∀ π', P k (YnX x hx k) π' → ArtinGalois.ZZ.Same π' (X.π x m) := by
      rintro k rfl; exact hm
    have kk := key (κ m) hk
    have hpt : ∃ π', P (κ m) (toE (q m) (iF m x hx) (gF m x hx)) π' := by
      rw [htoE]; exact kk.1
    have hs := formAtPoint_spec (q m) (iF m x hx) (P (κ m)) (hD m (iF m x hx)) (gF m x hx) hpt
    rw [htoE] at hs
    have fin : ∀ s : (Σ i, (ΛF m i →+* ℂ_[p])), s = ⟨iF m x hx, gF m x hx⟩ →
        s.2 ∈ (Hm m s.1).pts ∧ ArtinGalois.ZZ.Same ((Hm m s.1).π s.2) (X.π x m) := by
      rintro s rfl; exact ⟨hpt, kk.2 _ hs⟩
    exact fin (sel m x) (hsel m x hx)
  · intro aa
    change ∀ m i, ΛF m i at aa
    choose t1 ht1 using fun n => (q n).surjective (aa n)
    have tr : ∀ (Y : ∀ k, E k →+* ℂ_[p]) k n (h : k = n) (e : E k),
        Y n (cast (congrArg E h) e) = Y k e := by
      rintro Y k n rfl e; rfl
    have hfex : ∀ n, ∃ e : E n, κ n = n → ∀ Y : ∀ k, E k →+* ℂ_[p], Y n e = Y (κ n) (t1 n) := fun n => by
      by_cases h : κ n = n
      · exact ⟨cast (congrArg E h) (t1 n), fun _ Y => tr Y (κ n) n h _⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose f hf using hfex
    obtain ⟨b, hb⟩ := hF5 f
    refine ⟨b, fun x hx => (hb x hx).congr ?_⟩
    filter_upwards [hκm] with n hk
    have e1 := RingHom.congr_fun (hF n x hx) ((q n) (t1 n))
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply, Pi.evalRingHom_apply] at e1
    rw [ht1] at e1
    have fin : ∀ s : (Σ i, (ΛF n i →+* ℂ_[p])), s = ⟨iF n x hx, gF n x hx⟩ →
        YnX x hx n (f n) = s.2 (aa n s.1) := by
      rintro s rfl; exact (hf n hk (YnX x hx)).trans e1
    exact fin (sel n x) (hsel n x hx)

end ArtinGaloisProofs.SlicePointFormSelection
