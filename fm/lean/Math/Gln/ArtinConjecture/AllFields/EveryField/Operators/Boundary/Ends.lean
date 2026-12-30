import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.ArbitraryFace
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.PrincipalSeriesProduct
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Op.Bd
open Matrix Ch ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {K R B : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing B] {X : Side p K} {b : Bool} {S S' : Set (Pl K)}
namespace One

def col (w : Fin n × Fin 1 → B) (i : Fin n) : B := w (i, 0)

theorem rad_eq (w : Fin n × Fin 1 → B) : rad b w = Cx.rad b (col w) := Units.ext <| by
  have : mat w = replicateCol _ (col w) := by ext i j; rw [Subsingleton.elim j 0]; rfl
  simp only [rad, radMat, this]; rfl

theorem levi_eq (m : LeviGroup n 1 B) : levi m = Cx.levi m := Units.ext rfl
theorem cell_eq (w) (m : LA n 1 K) : cell X b w m = X.cell b (col w) m := by rw [cell, rad_eq, levi_eq]; rfl
theorem wt_eq (m : LA n 1 K) : cellWt R X S b m = X.cellWt R S b m := by rw [cellWt_eq, pow_one]; rfl
theorem sub_eq : endSub n 1 K b = Cx.endSub n K b := by simp only [endSub, Cx.endSub, endType, Cx.endType, Nat.Ico_succ_singleton]

theorem split_par (w) (m : LeviGroup n 1 B) : Cx.split b (rad b w * levi m) = (col w, m) := by rw [rad_eq, levi_eq, Lc.split_eq]

theorem triv (F : CoordSubspace K 1) : F = ⊥ ∨ F = ⊤ := (is_simple_module_of_finrank_eq_one (K := K) (A := K) (V := Fin 1 → K) (by simp)).eq_bot_or_eq_top F

def pl (v : SubspaceFlagVertex K n × SubspaceFlagVertex K 1) : SubspaceFlagVertex K n × SubspaceFlagVertex K 1 := (v.1, .plain v.2.g)

theorem leviVertex_eq_of_endSub_mem_flag {v : SubspaceFlagVertex K (n + 1)} (h : endSub n 1 K b ∈ v.fl) : Cx.leviVertex₂ b v = pl (leviVertex b v) := by
  obtain ⟨w, m, e⟩ := (Sh.Face.mem_par_end b).1 (Lc.toPar_mem (endSub n 1 K b) v.g)
  simp only [Cx.leviVertex₂, leviVertex, pl, ← sub_eq, Sh.Face.endVx_eq h, if_pos h, Vx.map, e, split_par, split_eq]; rfl

def cols (T : Set (Pl K)) : supportedOnPlaces (Fin n × Fin 1) T ≃ₜ supportedOnPlaces (Fin n) T where
  toFun w := ⟨col w.1, w.2.elim fun z e => ⟨col z, congrArg col e⟩⟩
  invFun w := ⟨w.1 ∘ Prod.fst, w.2.elim fun z e => ⟨z ∘ Prod.fst, congrArg (· ∘ Prod.fst) e⟩⟩
  left_inv w := Subtype.ext (funext fun _ => congrArg w.1 (Prod.ext rfl (Subsingleton.elim _ _)))
  continuous_toFun := continuous_induced_rng.2 <| continuous_pi fun i => continuous_pi_iff.1 (continuous_subtype_val (p := (· ∈ supportedOnPlaces (Fin n × Fin 1) T))) (i, 0)
  continuous_invFun := continuous_induced_rng.2 <| continuous_pi fun i => continuous_pi_iff.1 (continuous_subtype_val (p := (· ∈ supportedOnPlaces (Fin n) T))) i.1

theorem val_cols {T : Set (Pl K)} (w) : (cols (n := n) T w).1 = col w.1 := rfl

theorem isParTrace {T} (h : X.IsParTrace (n := n) S b T) : IsParTrace (n := n) (n' := 1) X S b fun s U => T s (cols _ '' U) := by
  have im {U} (t : Kron.IsTest .univ U) : Kron.IsTest .univ (cols (n := n) (X.cellPlaces S b) '' U) := t.image _ (Set.mapsTo_univ _ _)
  have pa {a : GA K (n + 1)} : (∃ w m, a = X.nat (rad b w * levi m)) → ∃ w m, a = X.nat (Cx.rad b w * Cx.levi m) := fun ⟨w, m, e⟩ =>
    ⟨col w, m, by rw [e, rad_eq, levi_eq]⟩
  refine ⟨fun s => (h.dist s).image _ (Set.mapsTo_univ _ _), fun s U l => h.len s _ (by simpa using l), fun s U t => h.closed s _ (im t), fun U t => ?_,
    fun s m => by simp only [h.atWild s fun a k => pa (m a k)], fun s k w m U t => ?_⟩
  · rw [mul_one]
    simp only [rad_eq, levi_eq]
    exact (h.cont _ (im t)).comp (f := fun (v : _ → (Fin n × Fin 1 → Af K) × LA n 1 K) i => (col (v i).1, (v i).2)) (by unfold col; fun_prop)
  rw [h.sym s (fun a m => pa (k a m)) (col w) m _ (im t), pow_one, Set.image_image, Set.image_image]
  refine congrArg (fun V => _ * V) (congrArg₂ T (by rw [rad_eq, levi_eq]) (Set.image_congr' fun z => ?_))
  have e := Sh.Face.par_mul (b := b) w z.1 m 1
  rw [_root_.map_one, mul_one] at e
  rw [show (cols _ z).1 = col z.1 from rfl, ← rad_eq, ← rad_eq, ← levi_eq, e, split_par, split_eq]; rfl

end One

set_option maxHeartbeats 600000 in
open One in
variable (n X b) in
theorem boundary_end [NeZero n] : ∃ u : ℤ_[p]ˣ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] S S' (H : Zeta.Hyp n R X S) δ, H.Ok δ → IsLev p S' → S ⊆ S' →
    IsBdry X b S' (lcoef p S (Sh.Face.pair H.π (X.principalSeriesAt H.W S fun _ : Fin 1 => δ))) u (H.endMap δ b) := by
  obtain ⟨u, k⟩ := join n 1 X b
  refine ⟨u, fun R _ _ S S' H δ h lv le => ?_⟩
  have tr := Side.isCellTrace (X := X) (n := n) (R := R) (b := b) h.lev
  obtain ⟨T, hT, eT⟩ := tr.smooth
  have pr := Sh.Face.isProd_left (X := X) H.π h.toIsChar
  generalize Sh.Face.pair H.π (X.principalSeriesAt H.W S fun _ : Fin 1 => δ) = σ at pr ⊢
  have sp : lcoef p S σ = ArtinAllFields.Bd.lcoef H δ := by
    refine le_antisymm (fun f m => ?_) (Submodule.span_le.2 fun _ ⟨f, a, g, c, e⟩ => e ▸ pr.mem a c)
    obtain ⟨e, he⟩ := pr
    obtain ⟨x, rfl⟩ : ∃ x, (e x).1 = f := ⟨e.symm ⟨f, m⟩, by simp⟩
    clear m
    induction x with
    | zero => simp
    | tmul f g => exact Submodule.subset_span ⟨_, f.2, _, g.2, he f g⟩
    | add x y a c => rw [map_add]; exact add_mem a c
  have inn (s : List (SubspaceFlagVertex K 1)) : Inner s := fun F _ => triv F
  have M (φ : SubspaceFlagVertex K 1 → SubspaceFlagVertex K 1) (e : ∀ (γ : GeneralLinearOver K 1) v, φ (γ • v) = γ • φ v) :
      (lev X (lcoef p S σ) (X.allow S H.𝓘)).IsMap (X.leviSys S H.π δ H.𝓘) id (Prod.map id φ) id :=
    ⟨fun _ _ => Prod.ext rfl (e _ _), fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => Submodule.mem_sup_left (sp.le m),
      fun s _ _ _ z a al => z a ⟨by rwa [List.map_map] at al, inn _⟩⟩
  have M₀ := M id fun _ _ => rfl
  have M₁ := M (.plain ·.g) fun _ _ => Vx.ext rfl (Set.image_empty _).symm
  obtain ⟨v, aw, eq⟩ := h.kunneth
  let H' : Hyp n 1 R X S b := ⟨H.W, X.ind S H.π δ, σ, X.allow S (step n H.𝓘 ∅), X.allow S (step n H.𝓘 {b}), X.allow S H.𝓘, fun s U => T s (cols _ '' U)⟩
  have sub (s) : (FaceEndSystem H').sub s = (X.parSys S b H.π δ H.𝓘).sub s := congrArg (fun F => (endSys X (coef S (cong p K _) H'.π) H'.A₀ H'.A₁ F).sub s) sub_eq
  have rc {f} (m : f ∈ (FaceEndSystem H').sub []) := (h.range_cell b _).1 ⟨f, (sub _).le m, rfl⟩
  refine k R _ _ S S' H' _ _ _ (X.one S δ) ?_ ⟨⟨h.nil, h.lev, lv, le, X.isSupp_allow h.lev⟩, X.isSupp_allow h.lev, X.isSupp_allow h.lev, ?_,
    fun s ne sh w m => ?_, isParTrace hT, fun f m => ?_, fun f m w a => ?_⟩ pr (X.leviAlexanderWhitney₂ S H.π δ H.𝓘 ∘ₗ Sys.map _ _ (Prod.map id id) id)
    (X.leviAlexanderWhitney₂ S H.π δ H.𝓘 ∘ₗ Sys.map _ _ (Prod.map id (.plain ·.g)) id) (eq.1.comp (M₀.isHom Md.valid_lev v)) ?_ (fun r f a g c => ?_) _ fun s sh f m mem => ?_
  · simp only [Side.one, Side.ord, Side.sys, Side.alive, Side.Allows, ← or_assoc, triv, true_or]
  · rw [sub_eq]; exact h.shapiro b
  · rw [cell_eq, and_iff_left (inn _)]
    refine (X.end_flag_iff_mem_alive_leviVx h.lev h.proper (Set.mem_singleton b) ne (sub_eq (n := n) (K := K) (b := b) ▸ sh) _ m).trans ?_
    rw [List.map_congr_left fun v m => congrArg Prod.fst (leviVertex_eq_of_endSub_mem_flag (sh v m))]; rfl
  · obtain ⟨a, c⟩ := Lc.mem_schwartzTensor.1 (rc m).1
    have a := a.precomp (cols (n := n) (X.cellPlaces S b)).isClosedEmbedding
    have c (w) := c (cols _ w)
    simp only [val_cols, ← wt_eq, ← cell_eq, Set.preimage_univ] at a c
    rw [Lc.mem_schwartzTensor]
    exact ⟨a, fun w => sp.ge (c w)⟩
  · simp only [cell_eq]; exact (Units.isUnit _).smul_left_cancel.1 ((rc m).2.1 (One.col w) a)
  · have := M₁.prism M₀ Md.valid_lev v fun s _ f m => ⟨Submodule.mem_sup_left (sp.le m), fun z a al => z a ⟨fun F sh => al F (by
      rw [List.map_append, List.map_map, List.map_map]; exact List.forall_mem_append.2 ⟨sh, sh⟩), inn _⟩⟩
    have := (this.left eq.1).cast (add_zero 0)
    rw [LinearMap.coe_comp, LinearMap.coe_comp]
    exact this
  · refine (congrArg (X.leviAlexanderWhitney₂ S H.π δ H.𝓘) ((M₀.map_of (pr.mem a c)).trans ?_)).trans (aw r f a g c)
    rw [Prod.map_id, List.map_id]; rfl
  have m := (sub s).le m
  have e := congr($(EndMap.toLevi_comp h b) (Sys.of _ s f))
  rw [LinearMap.comp_apply, (h.shapiro b).2.1.map_of m, (h.isCocycle tr.cocycle).1.cap_of End.valid_par v m, List.map_id] at e
  refine congrArg (X.leviAlexanderWhitney₂ S H.π δ H.𝓘) (e.trans (.trans ?_ (M₁.map_of (mem _)).symm))
  rw [mul_one, List.map_map]
  refine congrArg₂ _ (List.map_congr_left fun v m => leviVertex_eq_of_endSub_mem_flag (sh v (List.mem_of_mem_take m))) (funext fun a => ?_)
  simp only [id, Two.endCapSingle, Side.endCap, wt_eq, cell_eq]
  rw [← Lc.integ_image (cols (n := n) (X.cellPlaces S b)).surjective]
  refine congrArg _ (congrArg₂ integ (funext fun U => ?_) rfl)
  rw [eT, show X.cellFr b = cellFr (n := n) (n' := 1) X b by unfold cellFr; rw [sub_eq]; rfl]; rfl

end ArtinAllFields.EF.Op.Bd
