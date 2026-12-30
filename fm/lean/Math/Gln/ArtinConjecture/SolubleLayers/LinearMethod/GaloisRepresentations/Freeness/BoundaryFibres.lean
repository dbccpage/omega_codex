import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Minors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerLift.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Freeness.AbstractBundles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Freeness.Fibre
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Freeness.GaloisInvariants
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Asymmetry
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.GlobalCocycles
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Rep.Free
open ArtinSoluble.R hiding Setting
open ArtinSoluble.R.Layers ArtinSoluble.R.Setting Module Charts
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem count {M : Type} [AddCommGroup M] [Module k M] {Y Z : Submodule k M} {W : Bool → Submodule k M} {n}
    (f : ∀ s, FiniteDimensional k (W s) ∧ finrank k (W s) ≤ n) (y : Y ≤ W true ⊔ W false) (z : ∀ s, Z ≤ W s) (d : 2 * n ≤ finrank k Y + finrank k Z) (s) :
    (Y = W s ⊔ W !s) ∧ (Z = W s ⊓ W !s) ∧ n ≤ finrank k (W s) := by
  obtain ⟨_, _⟩ := f s
  obtain ⟨_, _⟩ := f !s
  replace y : Y ≤ W s ⊔ W !s := by cases s; exacts [y.trans (sup_comm ..).le, y]
  replace z := le_inf (z s) (z !s)
  have := Submodule.finrank_mono y
  have := Submodule.finrank_mono z
  have := Submodule.finrank_sup_add_finrank_inf_eq (W s) (W !s)
  exact ⟨Submodule.eq_of_le_of_finrank_le y (by omega), Submodule.eq_of_le_of_finrank_le z (by omega), by omega⟩

theorem lagrangian {D : R.Setting p} {Q : Finset D.Probe} {A : Type} [CommRing A] [Algebra A k] {u : A} {W : Bundle u D.Probe D.GK} (two : (2 : k) ≠ 0)
    (iso : ∀ v ∈ W.sec k (Layer.sub ⊤) Q k, ∀ w ∈ W.sec k (Layer.sub ⊤) Q k, form id (Layer.toFin ⊤ Q v) (Layer.toFin ⊤ Q w) = 0)
    (d : Fintype.card (Layer.Places ⊤ Q) ≤ finrank k (W.sec k (Layer.sub ⊤) Q k)) (b) :
    Q.card ≤ finrank k (part (Layer.sub ⊤) Q W (sign D k b)) ∧ ∃ J, ∀ a ∈ part (Layer.sub ⊤) Q W (sign D k b), (∀ i, a (sel J i) = 0) → a = 0 := by
  have c2 : Fintype.card (⊤ : D.Layer).Gal = 2 := Fintype.card_eq_nat_card.trans Red.relIndex_Kω
  have ch (b) := exists_principal (part (Layer.sub ⊤) Q W (sign D k b)) fun v hv w hw => by
    refine (mul_eq_zero.1 (.trans ?_ (iso _ hv _ hw))).resolve_left two
    rw [form, form, Fintype.sum_prod_type_right, ← Nat.cast_ofNat, ← c2, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Fintype.sum_congr _ _ fun g => Fintype.sum_congr _ _ fun q => ?_
    have e (a : Q ⊕ Q → k) := Sum.forall.1 (eqv_val (η := sign D k b) (a := a))
    simp only [Sum.map_inl, Sum.map_inr] at e
    simp only [Layer.toFin_inl, Layer.toFin_inr, id, e, smul_mul_smul_comm, ← sq, show ∀ g, sign D k b g ^ 2 = 1 from D.branch_sq b, one_smul]
  have le (b) : finrank k (part (Layer.sub ⊤) Q W (sign D k b)) ≤ Q.card := (ch b).elim fun J h =>
    (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.funLeft k k (sel J)).domRestrict _)
      ((injective_iff_map_eq_zero _).2 fun a z => Subtype.ext (h a.1 a.2 (congrFun z)))).trans (by simp)
  have : _ ≤ finrank k (part (Layer.sub ⊤) Q W (sign D k b)) + finrank k (part (Layer.sub ⊤) Q W (sign D k !b)) :=
    finrank_branches (H := Layer.sub ⊤) Red.relIndex_Kω two (σ := D.σK) (fun h => by simpa using (D.mem_Kω.1 h).2)
      (fun _ h => congrArg Units.val (D.branch_Kω _ h)) (fun _ h => congrArg Units.val (D.branch_Kω _ h)) (by cases b <;> simp [sign])
      (W.sec k (Layer.sub ⊤) Q k) fun _ h => ⟨R.Bundle.Mem.isFn h, R.Bundle.Mem.act h _⟩
  rw [Fintype.card_prod, c2, Fintype.card_coe] at d
  have := le !b
  exact ⟨by omega, ch b⟩

attribute [local instance] Moduli.isCompleteNoetherianLocal_iwasawa

theorem ctx {D : R.Setting p} {X : SliceRing p D.d} [X.Principal] {y : D.Pt X} (hy : D.MemOpenSet y) [Algebra (Iwasawa X.Λbar D.Γ) k]
    (z : ∀ a, algebraMap _ k a = 0 → a ∈ y.asIdeal) : CharP k p ∧ LagrangianBundles.BundleAsymmetry.Ctx y (Iwasawa X.Λbar D.Γ) ((D.VΓ X).base k) :=
  ⟨CharP.of_ringHom_of_ne_zero (algebraMap (Iwasawa X.Λbar D.Γ) _) p (Fact.out : p.Prime).ne_zero, open Moduli in
    ⟨hy, near_VΓ _ z, (VΓ_isRep subset_rfl).base _, (rowFixed_VΓ D X).map _,
    fun s => s.splits.lined_VΓ k D.K_le_E fun q hq j hj => Ne.isUnit (mt (z _) (simple_iff.1 (s.simple q hq) j hj)), fun s => s.isBundlePoint_field _ z⟩⟩

theorem rk_eq (D : R.Setting p) : rk D = D.K.toSubgroup.relIndex D.E.E * p := by rw [rk, ModelComparison₂.half_index D.K_le_E, mul_comm]

variable {D : Setting p} {X : Slice D.toR} [X.Principal] {Y : SelmerModules X} {θ : Bool → Bool → System D.K.toSubgroup (BoundaryRing D X.Λ)} (P : Split Y θ)
  {B : D.Layer} {Q : Finset D.Probe} {x : PrimeSpectrum (BoundaryRing D X.Λbar)} {y : D.Pt X.toSliceRing}

theorem R_harmless : D.R ⊆ Cube.harmlessSet (under x) := fun w h => General.harmless (D.R_ell w h) (D.R_good h) (D.R_deep w h) x

theorem safeAt (a : B.IsAnticyclotomic₂) (s : B.Sufficient y Q) : X.SafeAt B Q y := ⟨a.safe, s.splits, s.inU, s.simple⟩

theorem toBoundaryRing_alg (a) : toBoundaryRing X (algebraMap (Iwasawa X.Λ D.Γ) _ a) = algebraMap (BoundaryRing D X.Λ) _ (algebraMap _ _ a) := Reduction.map_algebraMap ..

theorem push_mem_lattice_boundary (s : B.Sufficient y Q) (t m) : ∀ w ∈ (Y.W false).lat Q m, R.Bundle.push (algebraMap _ (BoundaryRing D X.Λ)) w ∈ (P.W t).lat Q m :=
  push_mem_lat (toBoundaryRing X) toBoundaryRing_alg rfl (fun _ a b => (P.between t a b ((s.of_le le_top).anti bot_le)).1) m

variable [Algebra (Iwasawa X.Λ D.Γ) k]

theorem sec_true [Algebra (Iwasawa X.Λbar D.Γ) k] (f : Localization.AtPrime y.asIdeal →ₐ[Iwasawa X.Λbar D.Γ] k)
    (hf : ∀ a, f (algebraMap _ _ ((X.reduction D.Γ).π a)) = algebraMap _ k a) (hR : D.R ⊆ Cube.harmlessSet y) (a : B.IsAnticyclotomic₂) (s : B.Sufficient y Q) (w) :
    (Y.W w).sec k B.sub Q k = SelmerCocycleImage (Iwasawa X.Λbar D.Γ) Q B ((D.VΓ X.toSliceRing).base k) Y.relabel (cond w ∅ (pPlaces p)) := by
  obtain ⟨Z, h⟩ := Y.atlas w (safeAt a s) a (.inr hR) s
  obtain ⟨E, idem, e⟩ := LagrangianBundles.exists_projector s w
  rw [SelmerCocycleImage, cf, Submodule.map_comp]
  exact Submodule.ext fun v => (mem_iff_fixed h s.splits Y.relabel idem
    (fun v => (Set.ext_iff.1 (Y.truth w a (s.anti bot_le)) v).trans (e _ (Reduction.specBar (bot_le : ⊥ ≤ y)) v))
    f.toRingHom hf v).trans (exists_congr fun c => and_congr_left' (e k f c).symm)

variable [Algebra (BoundaryRing D X.Λ) k] [IsScalarTower (Iwasawa X.Λ D.Γ) (BoundaryRing D X.Λ) k] (o : IsOver k (boundaryRingReduction X) x)
include o

theorem over_under : IsOver k (X.reduction D.Γ) (under x) := fun a => by
  rw [IsScalarTower.algebraMap_apply _ (BoundaryRing D X.Λ), o, boundaryRing_pi_algebraMap]; rfl

theorem flags (a : B.IsAnticyclotomic₂) (s : B.Sufficient (under x) Q) (t) :
    (Y.W true).sec k B.sub Q k = (P.W t).sec k B.sub Q k ⊔ (P.W !t).sec k B.sub Q k ∧
    (Y.W false).sec k B.sub Q k = (P.W t).sec k B.sub Q k ⊓ (P.W !t).sec k B.sub Q k ∧
    Fintype.card (B.Places Q) ≤ finrank k ((P.W t).sec k B.sub Q k) := by
  obtain ⟨Z, h⟩ := Y.atlas true (safeAt a s) a (.inr R_harmless) s
  choose Z' h' pr using fun t => P.atlas t x (safeAt a s) a s
  refine count (Y := (Y.W true).sec k B.sub Q k) (W := fun t => (P.W t).sec k B.sub Q k) (fun t => rank_le_places (h' t) s.splits s.simple o (pr t))
    (sec_le_sup (toBoundaryRing X) toBoundaryRing_alg rfl h (fun t => ⟨_, h' t⟩) s.splits s.simple s.simple (over_under o) o (P.sup x a s))
    (fun t _ => mem_of_lat rfl (push_mem_lattice_boundary P s t)) ?_ t
  obtain ⟨_, f, z, hf⟩ := (over_under o).exists_alg
  obtain ⟨_, H⟩ := ctx s.inU z
  rw [sec_true f hf R_harmless a s, sec_true f hf R_harmless a s]
  exact finrank_add H s

theorem fib (hl : Y.relabel.lam = 1) (a : B.IsAnticyclotomic₂) (s : B.Sufficient (under x) Q) (b) :
    Fib (Layer.sub ⊤) B.sub Q (rk D.toR) (Y.W true) (Y.W false) P.W (sign D.toR k b) := by
  obtain ⟨_, f, z, hf⟩ := (over_under o).exists_alg
  obtain ⟨_, H⟩ := ctx s.inU z
  have s' := s.of_le le_top
  have a' := Layer.isAnticyclotomic_top (D := D.toR)
  have two : (2 : k) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq k p]; exact D.p_ne_two)
  choose Z h _ using fun t => P.atlas t x (safeAt a' s') a' s'
  have l (t) := lagrangian (W := P.W t) two (fun _ v _ => form_sec (h t) s'.splits s.simple o (P.iso t (s'.anti bot_le)) v) (flags P o a' s' t).2.2 b
  have e := sec_true (Y := Y) f hf R_harmless a s
  have e' := sec_true (Y := Y) f hf R_harmless a' s'
  refine ⟨two, fun t => (flags P o a' s' t).1, fun t => (flags P o a s t).2.1, ?_, ?_, ?_, fun t => (l t).1, fun t => (l t).2⟩
  · rw [e, e', e']; exact Fl_top_inf_Fl_le H s hl
  · rw [e, e, e']; exact exists_eqv_mem_Fl_top_sub_mem H s hl
  · rw [part, e', rk_eq]; exact finrank_comap_Fl_top H s hl

end ArtinSoluble.L.Rep.Free
