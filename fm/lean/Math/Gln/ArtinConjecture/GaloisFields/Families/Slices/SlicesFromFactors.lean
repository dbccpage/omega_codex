import Gln.ArtinConjecture.GaloisFields.Families.Slices.PointSelection
set_option autoImplicit false
open NumberField Matrix Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SliceFieldSequenceReindex

section sl
variable {p : ℕ} [Fact p.Prime] {B : ArtinSoluble.Z.Base p} {L : LimitField p} {A : Type} [CommRing A]

theorem slices_of (X : Family B L A) (star : Bool) (S' T' : ℕ → Set QPlace)
    (G : ℕ → Geo B star ∅) (tow : ∀ m, ArtinGalois.ZZ.Tower (G m))
    (hmod : ∀ᶠ m in NatHyperfilter, (G m).S = S' m ∧ (G m).T = T' m)
    (E : ℕ → Type) [∀ m, CommRing (E m)]
    (ι : ∀ m, (tow m).Lim →+* E m) (hfin : ∀ m, (ι m).Finite)
    (Pt : ∀ m, (E m →+* ℂ_[p]) → Form → Prop)
    (hocc : ∀ m Yn π', Pt m Yn π' → ∃ j, ∃ y' : ((tow m).D j).R →+* ℂ_[p],
      ∃ ev : WittExtendedSubring (G m).O ⊗[(G m).O] ((tow m).D j).R →+* ℂ_[p],
      ((tow m).D j).OccursInComplex (RingHom.id _) y' π' ∧ (∀ o r, ev (o ⊗ₜ r) = o * y' r) ∧ ∀ a, Yn (ι m a) = ev (a.1 j))
    (hhk : ∀ m, ∀ v ∉ (G m).S, ∀ i, ∃ h : E m, ∀ Yn π', Pt m Yn π' → Yn h = (π'.H B.ι v).coeff i)
    (H : ∀ m, ArtinGalois.HidaFactorExtension.HidaFac (E m))
    (hden : ∀ m i (a : (H m).Λ i), (∀ Y' : (H m).Λ i →+* ℂ_[p], (∃ π', Pt m (pull (H m) i Y') π') → Y' a = 0) →
      a = 0)
    (Ys : ∀ x, x ∈ X.pts → ∀ m, E m →+* ℂ_[p])
    (hYs : ∀ x (hx : x ∈ X.pts), ∀ᶠ m in NatHyperfilter, (∃ π', Pt m (Ys x hx m) π') ∧
      ∀ π', Pt m (Ys x hx m) π' → ArtinGalois.ZZ.Same π' (X.π x m))
    (hf5 : ∀ f : ∀ m, E m, ∃ b : A, ∀ x (hx : x ∈ X.pts), HasLim (fun m => Ys x hx m (f m)) (x b)) :
    Nonempty (ArtinGalois.ZZ.Slices X star S' T') := by
  have hp0 : ∀ m, ∃ Y' : (H m).Λ 0 →+* ℂ_[p], ∃ π', Pt m (pull (H m) 0 Y') π' :=
    fun m => exists_pt (H m) (hden m) 0
  choose Y0 π0 hY0 using hp0
  have ht : ∀ m, ∃ t : Tri (tow m), Good (tow m) (ι m) (Pt m) (pull (H m) 0 (Y0 m)) t :=
    fun m => good_of (hocc m) (hY0 m)
  choose t0 _ using ht
  let fac : (A →+* Ultra ℂ_[p]) → ∀ m, Σ i, ((H m).Λ i →+* ℂ_[p]) := fun x m =>
    if hx : x ∈ X.pts then
      ⟨(pi_factor ((Ys x hx m).comp (H m).q.symm.toRingHom)).choose,
        (pi_factor ((Ys x hx m).comp (H m).q.symm.toRingHom)).choose_spec.choose⟩
    else ⟨0, Y0 m⟩
  have key : ∀ x (hx : x ∈ X.pts) m (e : E m), (fac x m).2 ((H m).q e (fac x m).1) = Ys x hx m e := by
    intro x hx m e
    have hfac : fac x m = ⟨(pi_factor ((Ys x hx m).comp (H m).q.symm.toRingHom)).choose,
        (pi_factor ((Ys x hx m).comp (H m).q.symm.toRingHom)).choose_spec.choose⟩ := dif_pos hx
    have aux : ∀ (s : Σ i, ((H m).Λ i →+* ℂ_[p])) (i : Fin ((H m).n + 1)) (g : (H m).Λ i →+* ℂ_[p]),
        s = ⟨i, g⟩ → s.2 ((H m).q e s.1) = g ((H m).q e i) := by
      rintro s i g rfl; rfl
    rw [aux _ _ _ hfac]
    have hs := (pi_factor ((Ys x hx m).comp (H m).q.symm.toRingHom)).choose_spec.choose_spec
    have := congrArg (fun f => f ((H m).q e)) hs
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply] at this
    exact this.symm
  have hpull : ∀ x (hx : x ∈ X.pts) m, pull (H m) (fac x m).1 (fac x m).2 = Ys x hx m :=
    fun x hx m => RingHom.ext fun e => key x hx m e
  exact ⟨{
    G := G
    tow := tow
    n := fun m => (H m).n
    H := fun m i => hida (tow m) (ι m) (Pt m) (H m) (hfin m) (t0 m) (hocc m) (hhk m) (hden m) i
    i := fun x m => (fac x m).1
    pt := fun x m => (fac x m).2
    mod := hmod
    mem := fun x hx => by
      filter_upwards [hYs x hx] with m hm
      obtain ⟨⟨π', hπ⟩, hS⟩ := hm
      have hπ' : Pt m (pull (H m) (fac x m).1 (fac x m).2) π' := by rw [hpull x hx m]; exact hπ
      refine ⟨⟨π', hπ'⟩, ?_⟩
      have hsp := good_selectedPoint (tow m) (ι m) (Pt m) (H m) (t0 m) (fac x m).1 (fac x m).2 (good_of (hocc m) hπ')
      have h1 := hsp.1
      rw [hpull x hx m] at h1
      exact hS _ h1
    f5 := fun a => by
      obtain ⟨b, hb⟩ := hf5 (fun m => (H m).q.symm (fun i => a m i))
      refine ⟨b, fun x hx => (hb x hx).congr (Eventually.of_forall fun m => ?_)⟩
      show Ys x hx m ((H m).q.symm (fun i => a m i)) = (fac x m).2 (a m (fac x m).1)
      rw [← key x hx m]
      exact congrArg (fac x m).2 (congrFun ((H m).q.apply_symm_apply (fun i => a m i)) (fac x m).1) }⟩

end sl
end ArtinGaloisProofs.SliceFieldSequenceReindex
