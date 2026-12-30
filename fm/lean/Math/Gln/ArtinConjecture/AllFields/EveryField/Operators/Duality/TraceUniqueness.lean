import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.AffineBundle
import Gln.ArtinConjecture.AllFields.Chains.Index
noncomputable section
open scoped Classical TensorProduct
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.DualOperator
open Ch _root_.ArtinAllFields.Cx Lc
attribute [-simp] coe_units_inv
open Sys Split AffineBundleTrace
open Kron (IsTest IsDist)
section
variable {p g : ℕ} [Fact p.Prime] {R W Γ L I J Y Q : Type} [CommRing R] [AddCommGroup W] [Module R W] [Group Γ] [Group L] [TopologicalSpace Q] [T2Space Q]
  {act : Γ → I → I} {α : Γ → Q → Q} {wt : Γ →* R} {q : Γ →* L} {π : I → J} {Ψ : Sys R L J (Y → W)} {𝒮 : Submodule R (Y → W)} {tr tr' : List I → Set Q → R}

theorem comb {S : Kron.Site I Q R} (k : S.IsCocycle g tr) (k' : S.IsCocycle g tr') (r : R) : S.IsCocycle g (tr' - r • tr) where
  nil := by simp [k.nil, k'.nil]
  dist s a U V u v j := by simp [k.dist s a U V u v j, k'.dist s a U V u v j]; ring
  supp s U a u j := by simp [k.supp s U a u j, k'.supp s U a u j]
  sym γ m s U a u := by simp [← k.sym γ m s U a u, ← k'.sym γ m s U a u]; ring
  deg s l := by simp [k.deg s l, k'.deg s l]
  closed s U a u := by simp [ArtinSoluble.Z.K.cob_sub, ArtinSoluble.Z.K.cob_mul, k.closed s U a u, k'.closed s U a u]

theorem fibInt_sub (k : (site act α wt).IsCocycle g tr) (k' : (site act α wt).IsCocycle g tr') (r : R) (s) {a} (m : a ∈ schwartzTensor Q 𝒮) :
    fibInt (tr' - r • tr) s a = fibInt tr' s a - r • fibInt tr s a := funext fun y =>
  (integ_sub_left (k'.dist s trivial).empty ((k.dist s trivial).const_mul r).empty (isSch_section_of_mem_tests m y)).trans
    (congrArg _ (integ_mul_left (k.dist s trivial).empty (isSch_section_of_mem_tests m y) r))

variable (h : IsBundle act α q π Ψ 𝒮)
include h

theorem isCap (k : (site act α wt).IsCochain tr) : (bundle act α wt q π Ψ 𝒮).IsCap Ψ q π g (fibInt tr) := by
  have D (s) : IsDist .univ (tr s) := k.dist s trivial
  have vec (s) {a} (m : a ∈ schwartzTensor Q 𝒮) : fibInt tr s a = integ (tr s) fun w y => a (y, w) :=
    funext fun y => integ_map (D s) (mem_schwartzTensor.1 m).1 (LinearMap.proj (φ := fun _ => W) y)
  refine ⟨h.eqv, fun t _ => ⟨fun a m b n => funext fun y => integ_add (D t) (isSch_section_of_mem_tests m y) (isSch_section_of_mem_tests n y),
    fun r a m => funext fun y => integ_smul (D t) (isSch_section_of_mem_tests m y) r⟩, fun γ t _ a m => ?_,
    fun s t _ _ a m => h.le _ (integ_section_mem_of_mem_tests (D t) m fun _ _ => trivial),
    fun s t _ _ a m n => integ_section_mem_of_mem_tests (D t) (mem_schwartzTensor.2 ⟨(mem_schwartzTensor.1 m).1, n⟩) fun _ _ => trivial⟩
  have S := (mem_schwartzTensor.1 m).1
  have S' : IsSch .univ fun w y => a (y, α γ⁻¹ w) := S.precomp (h.homeo γ⁻¹).isClosedEmbedding
  rw [vec _ m, vec _ (h.valid.sub_act γ t a m)]
  refine (integ_map (D _) S' (wt γ • (h.base.lin (q γ)).mk' _)).trans (((h.base.lin _).map_smul _ _).symm.trans (congrArg _ ?_))
  rw [← integ_mul_left (D _).empty S', ← integ_image (e := α γ) (h.homeo γ).surjective]
  simp only [← h.mul, inv_mul_cancel, h.one]
  exact integ_congr S fun U hU _ => k.sym _ ⟨γ, rfl⟩ t U trivial hU

theorem exists_form (k : (site act α wt).IsCocycle g tr) : ∃ F : (cov (bundle act α wt q π (triv Ψ (Unit → R)) ⊤) q).Ch →ₗ[R] Unit → R,
    F = Sys.desc _ (fun s a => if s.length = g + 1 then fibInt tr s a else 0) ∧ (∀ s, ∀ a ∈ schwartzTensor Q (⊤ : Submodule R (Unit → R)), F (Sys.of _ s a) = fibInt tr s a) ∧
    ∀ x, F (d x) = 0 := by
  have nil (a : Unit × Q → R) : fibInt tr [] a = 0 := by ext; simp [fibInt, k.nil, integ]
  have co : (cov (bundle act α wt q π (triv Ψ (Unit → R)) ⊤) q).IsCo (fibInt tr) := by
    refine ⟨nil, ?_, ?_, fun γ => ?_⟩ <;> rintro (_ | ⟨x, s⟩)
    exacts [⟨by simp [nil], by simp [nil]⟩, (isCap h.scalar k.1).lin _ rfl, fun _ _ _ => nil _, (isCap h.scalar k.1).null _ _ (.refl _) rfl, by simp [nil],
      fun a m _ => (isCap h.scalar k.1).eqv γ.1 (x :: s) rfl a m]
  refine ⟨_, congrArg _ (funext₂ fun s a => ?_), fun _ _ => co.desc_of, Ch.ind (fun s a m => ?_) (by simp +contextual)⟩
  · split_ifs with l; rfl; ext; simp [fibInt, k.deg s l, integ]
  rw [co.desc_d (h.scalar.valid.res _ q.ker.subtype_injective) m]
  ext y
  rw [ArtinSoluble.Z.K.cob_apply]
  exact (integ_cob (fun t _ => k.dist t trivial) (isSch_section_of_mem_tests m y)).symm.trans (integ_eq_zero (isSch_section_of_mem_tests m y) fun U hU _ => k.closed s U trivial hU)

variable [AddCommGroup Q] {e : Q →+ Fin g → ℚ_[p]} [IsMulCommutative q.ker] (ad : IsAdic p e) (pos : g ≠ 0) (nil : IsNilpotent (p : R))
  (k : (site act α wt).IsCocycle g tr) (k' : (site act α wt).IsCocycle g tr') {τ : q.ker → Q} (de : IsDense p τ) (hα : ∀ γ : q.ker, α γ = (τ γ + ·))
  (hw : ∀ γ : q.ker, wt γ = 1) (unit : ∃ (i : I) (t : Fin g → q.ker) (U : Set Q), IsTest .univ U ∧ (∀ j, (τ (t j) + ·) '' U = U) ∧
    IsUnit (torus (fun γ : q.ker => act γ) i t (tr · U)))
include ad pos nil k k' de hα hw unit

theorem exists_mul : ∃ (r : R) (β : _), (site act α wt).IsCochain β ∧ ∀ s U, s.length = g + 1 → IsTest .univ U → (tr' - r • tr) s U = cob (β · U) s := by
  have := ad.group
  have nu (s) : (bundle act α wt q π (triv Ψ (Unit → R)) ⊤).null s = ⊥ := (Submodule.eq_bot_iff _).2 fun a m => funext fun z => congrFun (m z.2) z.1
  have va {Y : Type} : vanish R R (.univ : Set Y) = ⊥ := by ext a; simp [funext_iff]
  have aff : IsAffSys p (cov (bundle act α wt q π (triv Ψ (Unit → R)) ⊤) q) ⊤ .univ (id : Unit → Unit) fun γ _ => τ γ := by
    refine ⟨nil, h.scalar.valid.res _ q.ker.subtype_injective, fun γ a z => ?_, fun _ => rfl, fun s => (nu s).trans va.symm,
      isTopologicalBasis_isClopen, fun _ _ _ _ => trivial, fun _ _ => ⟨.univ, isCompact_univ, by simp⟩, fun _ => continuous_const, fun _ => de⟩
    have : α γ.1⁻¹ z.2 = z.2 - τ γ := eq_sub_of_add_eq' ((congrFun (hα γ) _).symm.trans ((h.homeo γ).apply_symm_apply z.2))
    show wt γ • a (z.1, α γ.1⁻¹ z.2) = _
    rw [hw, one_smul, this]
  have t := aff.isTrace ad (fun _ => tr) (fun _ => ⟨⟨k.nil, k.dist, k.supp, by
    rintro _ ⟨γ, rfl⟩; exact k.sym _ ⟨γ.1, Prod.ext rfl (Prod.ext (hα γ) (hw γ))⟩⟩, k.deg, k.closed⟩) (fun _ _ _ => .const _) fun _ => unit
  obtain ⟨F, -, o, -⟩ := exists_form h k
  obtain ⟨F', -, o', z⟩ := exists_form h k'
  obtain ⟨r, key⟩ : ∃ r : R, ∀ x, d x = 0 → F' x = r • F x := by
    have cd := LinearMap.congr_fun (hom_ext (f := Sys.desc _ _) (g := (vanish R R .univ).mkQ ∘ₗ F) fun s _ a m =>
      (t.desc_of m).trans (congrArg (vanish R R .univ).mkQ (o s a m).symm))
    obtain ⟨y, c, hy⟩ := t.surj _ ⟨1, trivial, rfl⟩
    have one : F y = 1 := sub_eq_zero.1 (va.le ((Submodule.Quotient.eq _).1 ((cd y).symm.trans hy)))
    refine ⟨F' y (), fun x dx => ?_⟩
    obtain ⟨w, e⟩ := t.inj (x - F x () • y) (by simp [c, dx]) ((cd _).trans ((Submodule.Quotient.mk_eq_zero _).2 (by simp [one])))
    ext; simpa [e, sub_eq_zero, mul_comm] using congrFun (z w) ()
  have c := comb k k' r
  obtain ⟨G, eG, oG, -⟩ := exists_form h c
  obtain rfl : G = F' - r • F := hom_ext fun s _ a m => by simp [o s a m, o' s a m, oG s a m, fibInt_sub k k' r s m]
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos
  have C := h.scalar.isCocycle c
  obtain ⟨b, hb, eq⟩ := IsCocycle.rigid (Φ := bundle act α wt q π (triv Ψ (Unit → R)) ⊤) (c := fibInt (tr' - r • tr)) (σ := 1) (S := ⊤) (fun _ _ _ => trivial)
    ⟨⟨fun _ _ => rfl, C.lin, C.eqv, C.sub, C.null⟩, C.closed⟩ h.scalar.valid
    (fun s _ => have : Module.Projective R ((bundle act α wt q π (triv Ψ (Unit → R)) ⊤).sub s) := projective_tests_top_of_isAdic ad
      .of_equiv (Submodule.quotEquivOfEqBot _ (by simp [nu])).symm) q.ker (fun _ _ _ _ => rfl) (fun n l => aff.exactAt ad (by omega))
    fun x dx => (LinearMap.congr_fun eG x).symm.trans (sub_eq_zero.2 (key x dx))
  have mem {U : Set Q} (t : IsTest .univ U) : Tori.box R U 1 ∈ schwartzTensor Q (⊤ : Submodule R (Unit → R)) := Tori.box_mem t trivial
  have D (s) : IsDist .univ fun U => if List.length s = g + 1 then b s (Tori.box R U 1) () else 0 := fun U V u v j => by
    dsimp only; split_ifs with l
    swap; · simp
    refine .trans (congrArg (b s · ()) (funext fun z => ?_)) (congrFun ((hb.lin s l).add _ (mem u) _ (mem v)) ())
    by_cases m : z.2 ∈ U <;> simp [m, Set.disjoint_left.1 j]
  refine ⟨r, _, ⟨by ext; simp, fun s _ => D s, fun s U _ _ j => Set.disjoint_univ.1 j ▸ (D s).empty, ?_⟩, fun s U l u => ?_⟩
  · rintro _ ⟨γ, rfl⟩ s U - u
    simp only [List.length_map]; split_ifs with l
    swap; · simp
    refine (congrFun ((hb.lin (s.map (act γ)) (by simpa)).smul (wt γ) _ (mem (u.image (h.homeo γ) (Set.mapsTo_univ _ _)))) ()).symm.trans
      (.trans ?_ (congrFun (hb.eqv γ s l _ (mem u)) ()))
    rw [← Homeomorph.preimage_symm]; rfl
  · refine (((integ_ite (c.dist s trivial).empty U (1 : R)).trans (mul_one _)).symm.trans (congrFun (eq s l _ (mem u)) ())).trans ?_
    rw [ArtinSoluble.Z.K.cob_apply]
    exact ArtinSoluble.Z.K.cob_congr fun t _ e => (if_pos (by omega)).symm

theorem htpy_trace : ∃ r : R, Htpy R (-g) ((bundle act α wt q π Ψ 𝒮).cap Ψ π g (fibInt tr')) fun x => r • (bundle act α wt q π Ψ 𝒮).cap Ψ π g (fibInt tr) x := by
  obtain ⟨r, β, hβ, eq⟩ := exists_mul h ad pos nil k k' de hα hw unit
  have kr : (site act α wt).IsCocycle g (r • tr) := by simpa [sub_smul] using comb k k (1 - r)
  have sm (s) {a} (m : a ∈ schwartzTensor Q 𝒮) : fibInt (r • tr) s a = r • fibInt tr s a := funext fun y => integ_mul_left (k.dist s trivial).empty (isSch_section_of_mem_tests m y) r
  have e : (bundle act α wt q π Ψ 𝒮).cap Ψ π g (fibInt (r • tr)) = r • Sys.cap _ Ψ π g (fibInt tr) := hom_ext fun s _ a m => by
    rw [LinearMap.smul_apply, (isCap h k.1).cap_of h.valid h.base m, (isCap h kr.1).cap_of h.valid h.base m, sm _ m]
    exact (Ψ.isCo_of.lin _).smul r _ (h.le _ (integ_section_mem_of_mem_tests (k.dist _ trivial) m fun _ _ => trivial))
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos
  refine ⟨r, ((isCap h hβ).htpy (isCap h k'.1) (isCap h kr.1) h.valid h.base fun s t _ l a m => ?_).trans (.of_eq (LinearMap.congr_fun e))⟩
  convert (Ψ.null (s.map π)).zero_mem
  rw [sm t m, ← fibInt_sub k k' r t m, sub_eq_zero]
  ext y
  rw [ArtinSoluble.Z.K.cob_apply]
  exact (integ_congr (isSch_section_of_mem_tests m y) fun U u _ => eq t U l u).trans (integ_cob (fun t _ => hβ.dist t trivial) (isSch_section_of_mem_tests m y))
end

variable {R Γ L I J M N M' N' : Type} [CommRing R] [Group Γ] [Group L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

theorem cap_homotopic_of_eq_cup {Φ : Sys R Γ I M} {Ψ : Sys R L J N} {q : Γ →* L} {π π' : I → J} {g c} (h : Φ.IsCocycle Ψ q π g c) (v : Φ.Valid) (w : Ψ.Valid)
    (act : ∀ γ i, π' (Φ.act γ i) = Ψ.act (q γ) (π' i))
    (up : ∀ s : List I, Ψ.sub (s.map π) ≤ Ψ.sub (s.map π ++ s.map π') ∧ Ψ.null (s.map π) ≤ Ψ.null (s.map π ++ s.map π')) (F : Φ.Ch →ₗ[R] Ψ.Ch)
    (eq : ∀ s, s ≠ [] → ∀ a ∈ Φ.sub s, F (Φ.of s a) = cup g (fun s => Ψ.of (s.map π')) c s a) : Htpy R (-g) (Φ.cap Ψ π g c) F := by
  let Θ : Sys R Γ I N := ⟨Φ.act, fun γ => Ψ.ρ (q γ), fun s => Ψ.sub (s.map π), fun s => Ψ.null (s.map π)⟩
  have u : Θ.Valid := ⟨v.act_one, v.act_mul, v.free, fun _ => w.lin _, by simp [Θ, w.ρ_one], by simp [Θ, w.ρ_mul],
    fun _ _ n l => w.sub_anti (by simpa) (List.map_subset _ l), fun _ _ n l => w.null_anti (by simpa) (List.map_subset _ l),
    fun γ s => by simpa only [Θ, h.list_act] using w.sub_act (q γ) (s.map π), fun γ s => by simpa only [Θ, h.list_act] using w.null_act (q γ) (s.map π)⟩
  have k : Φ.IsCocycle Θ id id g c := ⟨⟨fun _ _ => rfl, h.lin, h.eqv, by simp only [List.map_id]; exact h.sub, by simp only [List.map_id]; exact h.null⟩,
    by simp only [List.map_id]; exact h.closed⟩
  have a : Θ.IsMap Ψ q π id := ⟨h.act, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m, fun _ _ _ _ m => m⟩
  have b : Θ.IsMap Ψ q π' id := ⟨act, a.lin, a.eqv, fun s n _ m => w.sub_anti (by simpa) (List.subset_append_right ..) ((up s).1 m),
    fun s n _ _ m => w.null_anti (by simpa) (List.subset_append_right ..) ((up s).2 m)⟩
  have e {π} (b : Θ.IsMap Ψ q π id) {s a} (m : a ∈ Φ.sub s) : cup g (fun s => Ψ.of (s.map π)) c s a = (Θ.map Ψ π id ∘ₗ Φ.cap Θ id g c) (Φ.of s a) :=
    .trans (by simp) (k.desc_cap v u (b.isCo Ψ.isCo_of) m).symm
  rw [hom_ext fun s n x m => (eq s n x m).trans (e b m), hom_ext fun s _ x m => (h.cap_of v w m).trans (e a m)]
  exact ((a.prism b u w fun s _ _ m => ⟨(up s).1 m, fun m => (up s).2 m⟩).right (k.isHom v u)).cast (add_zero _)

variable [DifferentialGrading M] [DifferentialGrading N] [DifferentialGrading M'] [DifferentialGrading N']

def IsSwap (f : M →ₗ[R] M') (g : N →ₗ[R] N') (σ : M ⊗[R] N →ₗ[R] N' ⊗[R] M') : Prop :=
  ∀ i j : ℕ, ∀ x ∈ DifferentialGrading.X i, ∀ y ∈ DifferentialGrading.X j, σ (x ⊗ₜ y) = (-1 : ℤ) ^ (i * j) • (g y ⊗ₜ[R] f x)

theorem exists_swap (m : IsDifferentialGraded R M) (n : IsDifferentialGraded R N) (m' : IsDifferentialGraded R M') (n' : IsDifferentialGraded R N') {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} (hf : IsHom 0 f) (hg : IsHom 0 g) :
    ∃ σ, IsSwap f g σ ∧ IsHom 0 σ := by
  obtain ⟨σ, e⟩ : ∃ σ : M ⊗[R] N →ₗ[R] N' ⊗[R] M', ∀ {i j x y}, x ∈ DifferentialGrading.X i → y ∈ DifferentialGrading.X j → σ (x ⊗ₜ y) = ((i * j).negOnePow : ℤ) • (g y ⊗ₜ[R] f x) := by
    choose G e using fun i => n.exists_glue fun j => ((i * j).negOnePow : ℤ) • (TensorProduct.mk R N' M').compl₁₂ g f
    obtain ⟨F, k⟩ := m.exists_glue fun i => (G i).flip
    exact ⟨TensorProduct.lift F, fun a b => by rw [TensorProduct.lift.tmul, k _ _ a, LinearMap.flip_apply, e _ _ _ b]; rfl⟩
  refine ⟨σ, fun i j x a y b => by rw [e a b, ← Nat.cast_mul, Int.coe_negOnePow_natCast],
    fun k => KunnethModels.X_le m n ((DifferentialGrading.X (k + 0)).comap σ.toAddMonoidHom) fun i j l x a y b => ?_, KunnethModels.ind₂ m n (fun i j x a y b => ?_) (by simp +contextual)⟩
  · exact Set.mem_of_eq_of_mem (s := (DifferentialGrading.X (M := N' ⊗[R] M') (k + 0)).carrier) (e a b) (AddSubgroup.zsmul_mem _ (KunnethModels.tmul_mem (hg.deg b) (hf.deg a) (by omega)) _)
  rw [e a b, map_zsmul, d_tmul m n a, d_tmul n' m' (n := j) (hg.deg b), map_add, map_zsmul, e (m.d_mem a) b, e a (n.d_mem b)]
  simp only [hf.comm, hg.comm, mul_sub_one, sub_one_mul, Int.negOnePow_sub, Units.val_mul, Int.coe_negOnePow_natCast, smul_add, smul_smul]
  rw [mul_left_comm ((-1) ^ i), ← mul_pow]; simp [add_comm]

end ArtinAllFields.EF.Op.DualOperator
