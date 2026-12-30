import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.VectorGroupSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
variable {p : ℕ} [Fact p.Prime] [StableData p] [Stable p] {G Y : Type} [Group G] [TopologicalSpace Y] [T2Space Y]
  {Q H : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [T2Space Q] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {r : Representation ℤ H Q} (D : Frame p r) (α : HomeomorphismAction G Y) (f : G →* H)
namespace Frame

def sec : Representation ℤ G C(Y, Q) :=
  ⟨⟨fun γ => (AddMonoidHom.mk' (fun u : C(Y, Q) => (⟨fun y => r (f γ) (u (α.f γ⁻¹ y)), D.cont' continuous_const (by fun_prop)⟩ : C(Y, Q)))
    fun _ _ => by ext; simp).toIntLinearMap, by ext; simp⟩, fun _ _ => by ext; simp⟩

@[simp] theorem sec_apply (γ u y) : D.sec α f γ u y = r (f γ) (u (α.f γ⁻¹ y)) := rfl

@[simps] def total : HomeomorphismAction (Aff (D.sec α f)) (Y × Q) := ⟨fun a z => (α.f a.g z.1, a.v (α.f a.g z.1) + r (f a.g) z.2), by simp, by simp [add_assoc],
  fun _ => .prodMk (by fun_prop) (.add (by fun_prop) (D.cont' continuous_const continuous_snd))⟩

def onFr (a : Aff (D.sec α f)) (v : Aff (D.sec α f) × C(Y, Aff r)) : Aff (D.sec α f) × C(Y, Aff r) :=
  (a * v.1, ⟨fun y => ⟨a.v y, f a.g⟩ * v.2 (α.f a.g⁻¹ y), Aff.cont (a.v.2.add (D.cont' (continuous_const (y := f a.g)) (by fun_prop))) (by dsimp; fun_prop)⟩)

variable [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

theorem sphere_total_rep : Sp (cst (D.onFr α f) ((D.total α f).rep p)) ((tws (D.χ.comp f) (α.rep p)).comp (Aff.lin _))
    (Pic.comap (Aff.lin _) (Pic.comap f D.tw)) D.g fun s => D.ptr (s.map Prod.snd) := by
  have v := cst_valid (act := D.onFr α f) ((D.total α f).rep p) (fun _ => by ext <;> simp [onFr]) (fun _ _ _ => by ext <;> simp [onFr, add_assoc, mul_assoc])
    fun _ _ e => mul_eq_right.1 (congrArg Prod.fst e)
  let w : Aff (r.comp f) →* Aff (D.sec α f) := Aff.map (.id G) (.mk' (.const Y) fun _ _ => rfl) fun _ _ => rfl
  let β := (α.comap (Aff.lin _)).prod (D.act.comap (Aff.along r f))
  let π (a) := (w a, ContinuousMap.const Y (Aff.along r f a))
  have e (s : List _) : D.ptr ((s.map π).map Prod.snd) = D.ctr (s.map (Aff.along r f)) := by simp only [ctr, List.map_map]; rfl
  refine Sp.of_pull (r := w) (Ψ := bar (β.rep p)) Aff.lin_surj ((HomeomorphismAction.mn _).cst v)
    (cst_isMap π .id (fun a b => Prod.ext rfl (ContinuousMap.ext fun _ => (Aff.along r f).map_mul a b)) fun _ _ => rfl) .id
    (fun k => Tr.qis (n := D.g) (c := fun s => D.ptr (s.map Prod.snd)) ?_ k (v.res _ Subtype.val_injective) ((bar_valid _).res _ Subtype.val_injective) ?_)
    ⟨v, fun _ _ _ _ _ _ => map_add _ _ _, by rintro _ _ _ _ rfl; exact map_zero _, fun γ s _ a _ => ?_, fun s _ a _ => ?_⟩ ?_
  · exact D.isTrace (v.res _ Subtype.val_injective)
      (Aff.isVec (Homeomorph.continuousMapCongr (.refl Y) (D.adic.choose_spec.homeo.homeomorph _)).bijective) id (by intros; rfl) (fun _ => Set.bijOn_id _)
      (fun _ => rfl) (fun γ => γ.1.v) (fun y => Surjective.denseRange fun x => by exact ⟨⟨⟨.const Y x, 1⟩, rfl⟩, rfl⟩) (by intros; simp) Prod.snd (by intros; simp [onFr])
  · simp only [e]
    exact D.tr_prod (w := Aff.along r f) (Δ := (Aff.lin _).ker) (bar_valid _) (.aff _ _ _ D.div denseRange_id) _ (map_mul _) .id bijective_id (by intros; simp [β])
  · ext y
    refine Eq.trans (by simp only [parametrizedTrace_apply, List.map_map]; rfl)
      (D.tr_sym ⟨γ.v y, f γ.g⟩ _ (f' := Sc.slice y ((D.total α f).rep p γ a)) fun x => ?_)
    exact Eq.trans (congrArg ((D.total α f).rep p γ a).1 (by simp)) ((D.total α f).rep_f γ a (α.f γ.g⁻¹ y, x))
  · ext y
    refine (ArtinSoluble.Z.K.map_cob (LinearMap.proj y ∘ₗ (schwartzFunctions₃ (ZMod p) Y).subtype) _ _).trans (Eq.trans ?_ (D.tr_closed ((s.map Prod.snd).map (· y)) (Sc.slice y a)))
    rw [ArtinSoluble.Z.K.cob_map, ArtinSoluble.Z.K.cob_map]; rfl
  · simp only [e]
    exact D.gammaSpaceModel_prod (Aff.along r f) (Aff.lin _) f (fun _ => rfl) α

theorem transport (f' : G →* H) (h : C(Y, H)) (eqv : ∀ γ y, h (α.f γ y) * f' γ = f γ * h y) :
    Sp₀ (α.rep p) (α.rep p) ((Pic.comap f' D.tw)⁻¹ * Pic.comap f D.tw) id := by
  have e1 (γ y) : h y * f' γ = f γ * h (α.f γ⁻¹ y) := by rw [← eqv, α.f_inv]
  have e2 (γ y x) : r (h y) (r (f' γ) x) = r (f γ) (r (h (α.f γ⁻¹ y)) x) := by simpa using congrArg (r · x) (e1 γ y)
  let w : Aff (r.comp f') →* Aff (D.sec α f) := Aff.map (.id G) (.mk' (fun x => ⟨fun y => r (h y) x, D.cont' h.2 continuous_const⟩) fun _ _ => by ext; simp)
    fun γ x => ContinuousMap.ext fun y => e2 γ y x
  have wv (a y) : (w a).v y = r (h y) a.v := rfl
  have wg (a) : (w a).g = a.g := rfl
  let β := (α.comap (Aff.lin _)).prod (D.act.comap (Aff.along r f'))
  let π (a) : _ × C(Y, Aff r) := (w a, ⟨fun y => ⟨0, h y⟩ * Aff.along r f' a, Aff.cont (continuous_zero.add (D.cont' h.2 continuous_const)) (by dsimp; fun_prop)⟩)
  let E : Y × Q ≃ₜ Y × Q := ⟨⟨fun z => (z.1, r (h z.1) z.2), fun z => (z.1, r (h z.1)⁻¹ z.2), fun _ => by simp, fun _ => by simp⟩,
    continuous_fst.prodMk (D.cont' (by fun_prop) continuous_snd), continuous_fst.prodMk (D.cont' (by fun_prop) continuous_snd)⟩
  have hE (a z) : (D.total α f).f (w a) (E z) = E (β.f a z) := by simp [E, β, wv, wg, e2]
  have s := (D.sphere_total_rep α f).pull (β.mn (p := p)).bar w (cst_isMap π (Sc.pull E.symm)
    (fun a b => Prod.ext (w.map_mul a b) (by ext <;> simp [π, onFr, wv, wg, e2, ← mul_assoc, ← e1]))
    fun γ a => Subtype.ext (funext fun z => congrArg a.1 (E.eq_symm_apply.2 ((hE γ⁻¹ _).symm.trans (by rw [map_inv, E.apply_symm_apply]; rfl))))) fun _ => rfl
  let φ (u : C(Y, H)) : Sc p Y →ₗ[ZMod p] Sc p Y := (LinearMap.mulLeft _ (D.χ ∘ u)).restrict fun _ m => ⟨(D.lc.comp_continuous u.2).mul m.1, m.2.mul_left⟩
  have hφ {u : C(Y, H)} {f f' : G →* H} (e : ∀ γ y, u y * f' γ = f γ * u (α.f γ⁻¹ y)) (γ b) :
      φ u (tws (D.χ.comp f') (α.rep p) γ b) = tws (D.χ.comp f) (α.rep p) γ (φ u b) := by
    ext y; show D.χ (u y) * (D.χ (f' γ) * _) = D.χ (f γ) * (D.χ (u (α.f γ⁻¹ y)) * _)
    simp only [← mul_assoc, ← map_mul, e]; rfl
  have := (D.gammaSpaceModel_prod (Aff.along r f') (Aff.lin _) f' (fun _ => rfl) α).cancel (M := Pic.comap f D.tw) Aff.lin_surj
    (D.tr_prod (w := Aff.along r f') (bar_valid _) (.aff _ _ _ D.div denseRange_id) _ (map_mul _) .id bijective_id (by intros; simp)) (φ h) (hφ e1)
    ((s.cast (Pic.comap_comp ..).symm).congr fun s _ a _ => Subtype.ext (funext fun y => Eq.trans (by simp only [parametrizedTrace_apply, List.map_map]; rfl)
      (((D.tr_sym ⟨0, h y⟩ (s.map (Aff.along r f')) (f := Sc.slice y a) (f' := Sc.slice y (Sc.pull E.symm a))) fun x => by simp [E]).trans
        (congrArg _ (D.ctr_apply_eq_tr_slice _ _ _).symm))))
  refine (Sp.map this (α.mn.tws (D.χ.comp f')) (φ h⁻¹) (fun v => Subtype.ext (funext fun y => IsMean₂.mul.right (D.χ (h y)⁻¹) fun i => (v i).1 y))
    (hφ fun γ y => by simp [inv_mul_eq_iff_eq_mul, ← mul_assoc, e1])).spherical_of_twist.congr fun _ _ a _ => ?_
  ext y; show D.χ (h y)⁻¹ * (D.χ (h y) * a.1 y) = a.1 y
  rw [← mul_assoc, ← map_mul]; simp

end Frame
end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
