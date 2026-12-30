import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.AdelicSpheres
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.FixedPointDistribution
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.WildPlaceDegree
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
open Matrix
open ArtinSoluble.Z.K (Af Pl idem CMTypeData Witt)
variable {p : ℕ} [Fact p.Prime] {E J k : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] [Fintype J] [DecidableEq J] [StableData p] [Stable p]
  [Field k] [CharP k p] [IsAlgClosed k] [Algebra (ZMod p) k] {X : CMTypeData E p} {χ : Eˣ →* Witt p} {f : Witt p →+* k}

omit [StableData p] [Stable p] in
theorem nz_of_torus {r : GL J E →* GL J E} {A : Type} [AddCommGroup A] [Module (ZMod p) A] {ρ : ModPRepresentation p (EisensteinKronecker₂.TwistedAffineMap r) A} {n} {c : _ → A → k} (t : Fin n → J → E) (a : A)
    (fix : ∀ i, ρ ⟨t i, 1⟩ a = a) (ne : Kron.kuhn (c · a) (fun T => (⟨∑ i ∈ T, t i, 1⟩ : EisensteinKronecker₂.TwistedAffineMap r)) ≠ 0) : IsNotCoboundary ((bar ρ).res EisensteinKronecker₂.TwistedAffineMap.lin.ker.subtype) n c := fun b co e => by
  have := ArtinAllFields.Cx.Tori.Per.ω_D (0 : J → E) (S := Set.range t) (ts := .ofFn t) (b := fun s => b (s.map (⟨·, 1⟩)) a) ⟨co.1 a, by
    rintro _ ⟨i, rfl⟩; ext s
    exact (congrArg₂ b (by simp [EisensteinKronecker₂.TwistedAffineMap.ext_iff]) (fix i).symm).trans (co.4 ⟨⟨t i, 1⟩, rfl⟩ _ a trivial trivial)⟩ (by simp)
  refine ne (Eq.trans ?_ ((Kron.EulerLocalisation.kuhn_eq t _ _).trans this))
  refine Finset.sum_congr rfl fun σ _ => congrArg (HSMul.hSMul _) ?_
  rw [Kron.EulerLocalisation.D_apply, ← ArtinSoluble.Z.K.cob_map (c := (b · a)), e _ a trivial, cut, if_pos (by simp), List.map_ofFn]
  simp only [comp_def, vadd_eq_add, add_zero]

section
variable (T : Set (Pl E)) (r : GL J E →* GL J E)

def ratAff : EisensteinKronecker₂.TwistedAffineMap r →* Aff (adRep J T) := .mk' (fun a => ⟨PerfectRings.line _ a.v 1, (r a.γ).map (algebraMap E _)⟩) fun _ _ =>
  Aff.ext (funext fun _ => by simp [adRep_rat, PerfectRings.mat_line, PerfectRings.line_apply, add_smul]) (by simp)

theorem tra_ratAff_ker_lin : ActsByDenseTranslations p (ratAff T r) EisensteinKronecker₂.TwistedAffineMap.lin.ker :=
  have e (x : (EisensteinKronecker₂.TwistedAffineMap.lin (r := r)).ker) : x.1.γ = 1 := x.2
  ⟨.of bijective_of_rat (·.1.v) ⟨fun _ _ h => Subtype.ext (EisensteinKronecker₂.TwistedAffineMap.ext h (by simp [e])), fun v => ⟨⟨⟨v, 1⟩, rfl⟩, rfl⟩⟩ fun _ _ => by simp [e],
    fun _ => by simp [ratAff, e], (dense_line J T).mono (Set.range_subset_iff.2 fun x => ⟨⟨⟨x, 1⟩, rfl⟩, rfl⟩)⟩

theorem ratAff_f (a x) : (adFrame p J T).act.f (ratAff T r a) x = EisensteinKronecker₂.affAct _ a x := congrArg (PerfectRings.line _ a.v 1 + ·) (adRep_rat J T _ x)
end

section
variable {Γ Y : Type} [Group Γ] [TopologicalSpace Y]

def toEisensteinKroneckerSchwartz : Sc p Y ≃+ EisensteinKronecker₂.SchwartzSubmodule₂ (ZMod p) (ZMod p) (.univ : Set Y) :=
  ⟨⟨fun a => ⟨a, a.2.1, a.2.2, by simp⟩, fun a => ⟨a, a.2.1, a.2.2.1⟩, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

def HomeomorphismAction.of (a : Γ →* Y ≃ₜ Y) : HomeomorphismAction Γ Y := ⟨fun γ => a γ, by simp, by simp, fun γ => (a γ).continuous⟩
end

theorem isTwist (T : Set (Pl E)) : EisensteinKronecker₂.IsTwist k (PerfectRings.half T) (ratTw p J T) := fun ω c co ⟨t, a, fix, ne⟩ => by
  let α := HomeomorphismAction.of (EisensteinKronecker₂.affAct (r := .id (GL J E)) (PerfectRings.half T))
  obtain ⟨b, b1, b2⟩ := (adFrame p J T).model (ratAff T (.id _)) EisensteinKronecker₂.TwistedAffineMap.lin (GeneralLinearGroup.map (algebraMap E _)) (fun _ => rfl) α.mn.bar (tra_ratAff_ker_lin _ _)
    .id bijective_id .id fun γ a x => by rw [ratAff_f]; exact α.rep_f γ a x
  obtain ⟨φ, e, -, i⟩ := b1.isCocycle_of_spherical.exists_factor_gammaSpaceModel_iff (τ := line p (ω.comp EisensteinKronecker₂.TwistedAffineMap.lin)) (c' := fun s a => c s (toEisensteinKroneckerSchwartz a)) b2
    ⟨bar_valid _, fun s l a _ b _ => co.add default s l (toEisensteinKroneckerSchwartz a) trivial (toEisensteinKroneckerSchwartz b) trivial, by rintro s l _ _ rfl; exact co.null default s l 0 trivial rfl,
      fun γ s l a _ => co.nat (i := default) (j := default) γ s l (toEisensteinKroneckerSchwartz a) trivial, fun s l a _ => co.closed default s l _ trivial⟩
    (fun x _ => by simp [show x.1.γ = 1 from x.2])
    (nz_of_torus t (toEisensteinKroneckerSchwartz.symm a) (fun i => Subtype.ext (funext fun y => (fix i _).symm.trans (congrArg a.1 (α.f_inv _ y)))) ne)
  exact ((i _).2 (b1.map (τ := line p (ω.comp EisensteinKronecker₂.TwistedAffineMap.lin)) (fun _ => IsMean₂.mul.right _) φ (isMean_of_line φ) e)).3.pull'
    (E := EisensteinKronecker₂.schwartzBarResolution p (EisensteinKronecker₂.affAct (r := .id (GL J E)) (PerfectRings.half T)) .univ) (π := id) (f := fun _ _ a => toEisensteinKroneckerSchwartz.symm a)
    (by exact .strict _ (fun _ _ => rfl) (by intros; trivial) (by rintro _ _ _ _ _ rfl; rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
    |>.congr fun _ _ _ _ _ => by rw [List.map_id]; rfl

variable (J) in
theorem exists_dist [Nonempty J] (q : Kron.IsQuad X χ) (κ : Kron p 1 X.conn (f.toMonoidHom.comp χ)) : ∃ φ : _ →ₗ[ZMod p] k, φ ≠ 0 ∧
    Sp₀ ((HomeomorphismAction.of (EisensteinKronecker₂.glAct (PerfectRings.half (ArtinAllFields.Cx.wild p E \ X.conn)))).rep p) (line p (EisensteinKronecker₂.inverseDetCharacter (f.toMonoidHom.comp χ) *
      (algebraMap _ k).toMonoidHom.comp (invMonoidHom.comp ((adFrame p J X.conn).χ.comp (.comp (GeneralLinearGroup.map (algebraMap E _)) EisensteinKronecker₂.dual)))))
      ((Pic.comap EisensteinKronecker₂.dual (ratTw p J X.conn))⁻¹ * ratTw p J X.connᶜ) φ := by
  obtain ⟨c, ⟨t, a, fix, ne⟩, sp⟩ := EisensteinKronecker₂.exists_alpha q κ (isTwist (J := J) _)
  obtain ⟨_, _⟩ := (adFrame p J (ArtinAllFields.Cx.wild p E \ X.conn)).profinite
  let D := adFrame p J X.conn
  let w := ratAff (J := J) X.conn EisensteinKronecker₂.dual
  let u : GL J E →* GL J (Af E) := .comp (GeneralLinearGroup.map (algebraMap E _)) EisensteinKronecker₂.dual
  let α := HomeomorphismAction.of (EisensteinKronecker₂.glAct (J := J) (E := E) (PerfectRings.half (ArtinAllFields.Cx.wild p E \ X.conn)))
  let β := (α.comap EisensteinKronecker₂.TwistedAffineMap.lin).prod (D.act.comap w)
  have ac : D.act.comap w = .of (EisensteinKronecker₂.affAct _) := by unfold HomeomorphismAction.comap HomeomorphismAction.of; congr 1; exact funext₂ (ratAff_f _ _)
  obtain ⟨φ, ne, s⟩ := (D.gammaSpaceModel_prod w EisensteinKronecker₂.TwistedAffineMap.lin u (fun _ => rfl) α).factor (τ := line p (EisensteinKronecker₂.inverseDetCharacter (f.toMonoidHom.comp χ))) (M := ratTw p J X.connᶜ)
    (m := Fintype.card J) (c' := fun s a => c s (toEisensteinKroneckerSchwartz (Sc.pull (.prodComm _ _) a))) (fun g => by exact ⟨⟨0, g⟩, rfl⟩)
    (D.tr_prod (bar_valid _) (tra_ratAff_ker_lin _ _) w w.map_mul .id bijective_id fun γ a y x =>
      Eq.trans (congrArg (β.rep p γ a).1 (Prod.ext (by simp [β, show γ.1.γ = 1 from γ.2]) (by rfl))) (β.rep_f γ a (y, x)))
    (by
      rw [ac]
      refine ⟨(HomeomorphismAction.mn _).bar, fun _ => IsMean₂.mul.right _, .congr (sp.pull' (π := id) (f := fun _ _ a => toEisensteinKroneckerSchwartz (Sc.pull (.prodComm _ _) a)) ?_) fun _ _ _ _ _ => by rw [List.map_id]⟩
      exact .strict _ (fun _ _ => rfl) (by intros; trivial) (by rintro _ _ _ _ _ rfl; rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
    (by
      rw [ac]
      exact nz_of_torus t (Sc.pull (.prodComm _ _) (toEisensteinKroneckerSchwartz.symm a))
        (fun i => Subtype.ext (funext fun y => (fix i _).symm.trans (congrArg a.1 (Homeomorph.apply_symm_apply _ y.swap)))) ne)
  refine ⟨φ, ne, Sp.cast (Sp.spherical_of_twist (χ := D.χ.comp u) (Sp.map s (ActsByMeans.tws (by exact fun _ => IsMean₂.mul.right _) _) .id .id fun γ b => ?_)) (by rw [Pic.comap_comp]; rfl)⟩
  have := ((((Group.isUnit γ).map u).map D.χ).map (algebraMap _ k)).ne_zero
  show _ * b = D.χ (u γ) • (_ * algebraMap _ k (D.χ (u γ))⁻¹ * b)
  rw [Algebra.smul_def, map_inv₀]; field_simp

variable (J E) in
def shears : Representation ℤ (GL J E × ℤˣ) (J → E) :=
  ⟨⟨fun g => g.2 • g.1⁻¹.1.vecMulLinear.toAddMonoidHom.toIntLinearMap, LinearMap.ext (by simp)⟩,
    fun _ _ => LinearMap.ext (by simp [-coe_units_inv, smul_vecMul, smul_smul, mul_comm])⟩

theorem shears_apply (g a) : shears E J g a = g.2 • (a ᵥ* g.1⁻¹.1) := rfl

def shear : Aff (shears E J) →* GL (J ⊕ Unit) E := MonoidHom.toHomUnits
  ⟨⟨fun a => fromBlocks a.g.1.1 0 (replicateRow Unit (a.v ᵥ* a.g.1.1)) (a.g.2 • 1), by simp⟩, fun a b => by
    simp [-coe_units_inv, fromBlocks_multiply, shears_apply, add_vecMul, smul_vecMul, smul_smul, mul_comm, ← replicateRow_vecMul]⟩

theorem shear_val (a : Aff (shears E J)) : (shear a).1 = fromBlocks a.g.1.1 0 (replicateRow Unit (a.v ᵥ* a.g.1.1)) (a.g.2 • 1) := rfl

theorem char_shear {M : Type} [CommMonoid M] (ω : GL (J ⊕ Unit) E →* M) (i : J) : ∃ g, ω (shear ⟨0, 1, -1⟩) = ω (shear ⟨0, g, 1⟩) := by
  let A : Matrix J J E := diagonal fun j => if j = i then -1 else 1
  refine ⟨.mkOfMulEqOne A A (by simp +contextual [A]), ((Group.isUnit (GeneralLinearGroup.swap E (.inl i) (.inr ()))).map ω).mul_left_cancel ?_⟩
  rw [mul_comm, ← map_mul, ← map_mul]
  refine congrArg ω (Units.ext ?_)
  simp only [Units.val_mul, shear_val, zero_vecMul, replicateRow_zero, Units.val_one, Units.val_mkOfMulEqOne, A, ← diagonal_one, ← diagonal_smul, fromBlocks_diagonal]
  ext (a | a) (b | b) <;> simp [Matrix.swap, Equiv.swap_apply_def] <;> grind

theorem ratTw_dual (q : Kron.IsQuad X χ) (κ : Kron p 1 X.conn (f.toMonoidHom.comp χ)) (odd : p ≠ 2) :
    Pic.comap EisensteinKronecker₂.dual (ratTw p J X.conn) = ratTw p J X.connᶜ := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty J
  · have this (L : Pic p (GL J E)) : L = 1 := by rw [← Pic.comap_id L, Subsingleton.elim (MonoidHom.id _) 1, comap_one]
    exact (this _).trans (this _).symm
  obtain ⟨w, hw, one⟩ := exists_other q
  have ex := exists_dist (J ⊕ Unit) q κ
  rw [hw] at ex
  generalize (_ * _ : GL (J ⊕ Unit) E →* k) = ω at ex
  obtain ⟨φ, ne, sp⟩ := ex
  have sp := Sp.res sp shear
  let s : GL J E →* Aff (shears E J) := (Aff.inr _).comp (.inl _ _)
  obtain ⟨_, _⟩ := (adFrame p J {w}).profinite
  let Y : Set (J → PerfectRings.half {w}) := {y | y ≠ 0}
  have op : IsOpen Y := isOpen_ne
  have := op.locallyCompactSpace
  let h : (J → PerfectRings.half {w}) × (Unit → PerfectRings.half {w}) ≃ₜ (J ⊕ Unit → PerfectRings.half {w}) := Homeomorph.sumArrowHomeomorphProdArrow.symm
  let α := (HomeomorphismAction.of (EisensteinKronecker₂.glAct (PerfectRings.half {w}))).comap (shear (J := J) (E := E))
  have act (a z) : α.f a (h z) = h (PerfectRings.mat _ a.g.1.1 z.1, (fun _ => PerfectRings.form _ (a.v ᵥ* a.g.1.1) z.1) + a.g.2 • z.2) := by
    show PerfectRings.mat _ (shear a).1 (Sum.elim z.1 z.2) = Sum.elim _ _
    ext1 (_ | _) <;> simp [PerfectRings.mat_apply, PerfectRings.form_apply, shear_val]
  have mem (z) : h z ∉ Set.range (h ∘ Prod.map ((↑) : Y → _) id) ↔ z.1 = 0 := by
    rw [Set.range_comp, h.injective.mem_set_image, Set.range_prodMap, Subtype.range_coe]; simp [Y]
  have := twist_origin (adFrame p Unit {w}) (adFrame p Empty {w}) odd ((exists_adFrame _ _ _).choose_spec.trans (by simp))
    (by rw [adFrame, (exists_adFrame _ _ _).choose_spec]; simp [one]) (ρ := shears E J) (by simp [shears_apply])
    (Units.map (Int.castRingHom _).toMonoidHom) (fun u x => funext fun _ => Subtype.ext (by rcases Int.units_eq_one_or u with rfl | rfl <;> simp [adRep_apply]))
    α (h.isOpenEmbedding.comp (op.isOpenEmbedding_subtypeVal.prodMap .id))
    (.mk' (fun a => ⟨fun y _ => PerfectRings.form _ a y.1, by fun_prop⟩) fun _ _ => by ext : 2; simp [PerfectRings.form_apply, add_smul, Finset.sum_add_distrib])
    (fun y => by
      obtain ⟨i, ne⟩ := ne_iff.1 y.2
      exact (DenseRange.piMap fun _ : Unit => dense_smul ne).mono (Set.range_subset_iff.2 fun a => ⟨Pi.single i (a ()), funext fun _ => by simp [PerfectRings.form_apply, Pi.single_apply]⟩))
    (fun a u y x => by simp [act])
    (h.surjective.forall.2 fun z m => by rw [mem] at m; simp only [act, mem]; simp [m, Prod.ext_iff]; rfl) (ω := ω.comp shear) (char_shear ω i) ne sp
  rwa [← Pic.comap_comp, map_mul, map_inv, ← Pic.comap_comp, inv_mul_eq_one, ratTw_block p X.connᶜ _ (.id _) (by simp [s, shear_val]), Pic.comap_id,
    ratTw_block p _ _ EisensteinKronecker₂.dual fun g => ?_] at this
  show ((shear.comp s) g)⁻¹.1ᵀ = fromBlocks g⁻¹.1ᵀ 0 0 1
  rw [← map_inv]; generalize g⁻¹ = g; simp [s, shear_val, fromBlocks_transpose]

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
