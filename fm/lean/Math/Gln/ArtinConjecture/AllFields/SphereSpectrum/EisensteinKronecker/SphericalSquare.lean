import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Fourier
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Join
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open PerfectRings
open ArtinSoluble.Z.K (cob cob_apply map_cob cob_map prism)
variable {p : ℕ} [hp : Fact p.Prime] {E 𝔞 𝔟 k J : Type} [Field E] [CharZero E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [AddCommGroup 𝔞] [Module E 𝔞] [TopologicalSpace 𝔞] [Tate 𝔞] [ContinuousConstSMul E 𝔞] [One 𝔞]
  [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [Tate 𝔟] [ContinuousConstSMul E 𝔟] [One 𝔟] [Fintype J] [DecidableEq J]
  [PerfectRing k p] [Algebra (ZMod p) k] [PerfectRing (Meas (J → 𝔟) k) p] [PerfectRing (PseudoMeasure (J → 𝔟) k) p]
  {D : Kernel p E 𝔞 𝔟 k} {ω : GL J E →* k} {n : ℕ} (q : Sym E 𝔟 k J →* Sym E 𝔟 k J) {O : Set (J → 𝔞)} (hO : ∀ g, Set.MapsTo (affAct 𝔞 (q g).a) O O)
  {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']

def SchwartzSubmodule₂.comap {j : Y' → Y} (e : Topology.IsClosedEmbedding j) {O O'} (h : ∀ y, j y ∈ O → y ∈ O') : SchwartzSubmodule₂ k k O →+ SchwartzSubmodule₂ k k O' :=
  .mk' (fun f => ⟨fun y => f.1 (j y), f.2.1.comp_continuous e.continuous, f.2.2.1.comp_isClosedEmbedding e, fun y n => f.2.2.2 _ (mt (h y) n)⟩) fun _ _ => rfl

variable (p) in
theorem SchwartzSubmodule₂.mem_of_fibres [T2Space Y] {R : Type} [CommRing R] [Module (ZMod p) R] {O : Set Y} {B : AddSubgroup (SchwartzSubmodule₂ R R O)} (f : SchwartzSubmodule₂ R R O)
    (h : ∀ v ≠ 0, ∀ w : SchwartzSubmodule₂ (ZMod p) (ZMod p) O, w.1 = (f.1 ⁻¹' {v}).indicator 1 → scMul R R O p w v ∈ B) : f ∈ B := by
  have (v : R) : ∃ g ∈ B, ∀ y, g.1 y = if f.1 y = v then v else 0 := by
    obtain rfl | ne := eq_or_ne v 0
    · exact ⟨0, zero_mem _, by simp⟩
    have m := OrientedSphereDiagram.indicator_mem_schwartz (k := ZMod p) (OrientedSphereDiagram.isCompact_fiber f.2.1 f.2.2.1 ne) (f.2.1 _)
    exact ⟨_, h v ne ⟨_, m.1, m.2, fun y n => by simp [f.2.2.2 y n, ne.symm]⟩ rfl, by simp [Set.indicator_apply]⟩
  choose g m e using this
  rw [show f = ∑ v ∈ (OrientedSphereDiagram.finite_range f.2.1 f.2.2.1).toFinset, g v by ext; simp [e]]
  exact sum_mem fun v _ => m v

def ev0 : PseudoMeasureFunctions 𝔞 𝔟 k J →+ k := .mk' (fun f => massPs (f 0)) fun _ _ => map_add _ _ _

theorem evalZero_mean (v : Fin p → PseudoMeasureFunctions 𝔞 𝔟 k J) (h : ∀ i, ∃ m, ps m = v i 0) : ev0 (mean v) = mean fun i => ev0 (v i) := by
  choose m e using h
  simp only [ev0, AddMonoidHom.mk'_apply, mean_apply, ← e, massPs_ps]
  rw [← IsMean.hom ps m, massPs_ps, IsMean.hom Meas.mass m]

theorem cEnd_means (Ω h) : (cEnd ω q hO (symRep (𝔞 := 𝔞) q Ω h)).Means p :=
  ⟨by dsimp only [symRep]; exact mulRep_mean, fun g v => funext fun _ => (smul_mean₂.right (ω _)).comp (.hom (Sym.aut (q g))) (v · _), opt_closed bot_closed fun _ =>
    ⟨fun v h => ⟨MeanClosed.mem (S := (SchwartzSubmodule₂ k (PseudoMeasure (J → 𝔟) k) O : Set (PseudoMeasureFunctions 𝔞 𝔟 k J))) v fun i => (h i).1,
      fun x _ => (closed_of_perfect mean_pow lam_perfect).mem (v · x) fun i => (h i).2 x trivial⟩⟩⟩

theorem join_means (Ω h) : (join D ω q hO (symRep (𝔞 := 𝔞) q Ω h)).Means p :=
  have m := cEnd_means (p := p) (ω := ω) q hO Ω h
  ⟨m.1, m.2, opt_closed m.3 (opt_closed (fun _ => closed_of_perfect mean_pow_pi D.R_perfect) fun _ => closed_of_perfect mean_pow_pi D.mem_Oh_of_pow_mem)⟩

variable [StableData p] [Stable p] {L : Pic p (GL J E)}

theorem exists_cEnd {z} (hz : (cube 𝔟 ω).IsSph (Pic.comap Heis.lin L) n z) :
    ∃ y, (cEnd ω q hO (symRep q {y | y.1 ∈ O} fun g _ m => hO g m)).IsSph (Pic.comap (Sym.lin.comp q) L) n y ∧
      ∀ s f x, y s f x = z (s.map (Prod.map (Heis.ofSym.comp q) id)) (toSc fun l => f.1 (x, l)) := by
  let r := Heis.ofSym.comp q
  have s := hz.pull (Y := ⟨(cube 𝔟 ω).act.comp r, heisRep.comp r, (cube 𝔟 ω).σ.comp r, _, fun g => (cube 𝔟 ω).map_mem (r g)⟩) (q := r) (π := id) (a := .id _) (b := .id _)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, by simp⟩ ⟨fun _ => hz.means.1 _, fun _ => hz.means.2 _, hz.means.3⟩ .id fun _ _ => rfl
  rw [← Pic.comap_comp] at s
  let e := (SchwartzSubmodule₂.curry k (J → 𝔟) O).symm.toLinearEquiv (R := ZMod p) (ZMod.map_smul _)
  let μ := (scMul k _ O p).compr₂ e.toLinearMap
  have eμ (a b y) : (μ a b).1 y = a.1 y.1 • b.1 y.2 := rfl
  have te : IsTensorProduct μ := .of_equiv (scMul_tensor.equiv ≪≫ₗ e) fun _ _ => rfl
  clear_value μ
  obtain ⟨y, sy, ey⟩ := s.tensor (cEnd_means (ω := ω) q hO {y | y.1 ∈ O} fun g _ m => hO g m) rfl
    (.ofRep (scRep ((affAct 𝔞).comp (Sym.aff.comp q)) (.trivial (ZMod p) _ (ZMod p)) O hO) fun _ => scRep_mean .id) μ
    (biadditiveToBilinear p (fun a b => (scMul k _ O p a b).1) (fun _ _ _ => funext fun _ => add_smul ..) fun _ _ _ => funext fun _ => smul_add ..) te
    (fun _ _ => by ext; simp only [eμ, coe_mean, mean_apply]; exact IsMean₂.smul _ _) (fun v w => congrArg Subtype.val (scMul_mean (k := k) v w))
    (fun g a b => by
      ext y
      rw [symRep_apply, eμ, eμ, mul_smul_comm]
      exact congrArg (a.1 _ • ·) (by simp [heisRep_apply, yAct_symm, affAct_symm, r]))
    (fun g a b => funext fun x => .trans (by simp [psRep_apply, r, ambientTwistedRep_apply, biadditiveToBilinear]; rw [ZMod.map_smul]; exact ZMod.map_smul (DistribSMul.toAddMonoidHom _ (ω _)) _ _)
      (ZMod.map_smul ((cube 𝔟 ω).σ (r g)) (a.1 ((affAct 𝔞 (q g).a).symm x)) b))
    fun S a b => by
      simp only [opt]; split_ifs
      exacts [fun m => ⟨(scMul k _ O p a b).2, fun x _ => ZMod.smul_mem m (a.1 x)⟩, fun (e : b = 0) => by rw [e, map_zero]; rfl]
  refine ⟨y, sy, fun l f x => ?_⟩
  rw [toSc_eq (φ := fun l => f.1 (x, l)) ((SchwartzSubmodule₂.curry k _ O f).1 x) fun _ => rfl]
  refine te.inductionOn f (fun a b => ?_) fun f g a b => ?_
  · rw [ey, show (SchwartzSubmodule₂.curry k _ O (μ a b)).1 x = a.1 x • b from Subtype.ext (funext fun _ => eμ ..)]; exact (ZMod.map_smul (hz.tot.hom _) _ _).symm
  · rw [sy.tot.add, Pi.add_apply, a, b, ← hz.tot.add]; rfl

variable (D) in
theorem exists_sq {z} (hz : (cube 𝔟 ω).IsSph (Pic.comap Heis.lin L) n z) : ∃ Z, IsSq D ω z Z :=
  let ⟨_, s, e⟩ := exists_cEnd (𝔞 := 𝔞) (.id _) (O := .univ) (fun _ _ => id) hz
  exists_isSq s.tot s.closed e

theorem IsSq.sph {z Z} (h : IsSq D ω z Z) (hz : (cube 𝔟 ω).IsSph (Pic.comap Heis.lin L) n z) :
    (join D ω q hO (symRep q {y | y.1 ∈ O} fun g _ m => hO g m)).IsSph (Pic.comap (Sym.lin.comp q) L) n (pull q id (SchwartzSubmodule₂.incl (Set.subset_univ _)) (.id _) Z) := by
  obtain ⟨y, s, e⟩ := exists_cEnd q hO hz
  obtain rfl : y = pull id some (AddMonoidHom.id _) (.id _) (pull q id (SchwartzSubmodule₂.incl (Set.subset_univ _)) (.id _) Z) := by
    funext l f x
    have := h.valueEq (l.map (Prod.map q id)) (SchwartzSubmodule₂.incl (Set.subset_univ _) f) x
    simp only [EisensteinKronecker₂.pull_apply, List.map_map, e] at this ⊢; exact this.symm
  have t := CarrierData.Hom.tot (X := whole D ω) (X' := join D ω q (O := .univ) (fun _ _ => id) (symRep q {y | y.1 ∈ O} fun g _ m => hO g m)) (q := q) (π := id)
    (a := SchwartzSubmodule₂.incl (Set.subset_univ _)) (b := .id _) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, by simp⟩ h.tot
  refine (join_excision D ω q hO _).1.sph (join_means ..) .id ⟨t.1, t.2, fun l f => ?_, t.4⟩ (by rw [cob_pull, h.closed, map_zero]) s
  by_cases n : none ∈ lab l
  · simpa only [opt, if_pos n] using t.3 l f
  obtain ⟨l, rfl⟩ := exists_list (π := some) (s := l) fun x m => Option.ne_none_iff_exists.1 fun e => n (e ▸ m)
  simp only [labels_map_prodMap, opt_image]; exact s.tot.mem l f

theorem IsSq.abs {z Z} (h : IsSq D ω z Z) (hz : (cube 𝔟 ω).IsSph (Pic.comap Heis.lin L) (n + 1) z) (a : GL J E →* Y ≃ₜ Y) (j : (J → 𝔞) × (J → 𝔟) ≃ₜ Y)
    (eqv : ∀ γ y, j (yAct 𝔞 𝔟 ⟨0, γ⟩ y) = a γ (j y)) {Ω} (hΩ : ∀ γ, Set.MapsTo (a γ) Ω Ω) (su : ∀ y, j y ∈ Ω → y.1 ≠ 0 ∧ y.2 ∈ off 𝔟 k (∅ : Set (J → E))) :
    (schwartzBarResolution p a Ω hΩ).Spherical (chr p ω) L n fun _ l f =>
      prism (·, some none) (·, none) (fun t => massPs (Z (t.map (Prod.map Sym.ofGeneralLinear id)) (toSc fun y => f.1 (j y) • 1) 0)) l := by
  let q : Sym E 𝔟 k J →* Sym E 𝔟 k J := ⟨⟨fun g => ⟨⟨0, g.a.γ⟩, g.ξ, g.cont⟩, rfl⟩, fun _ _ => Sym.ext (by ext1 <;> simp) rfl⟩
  have q0 (g : _) : affAct 𝔞 (q g).a 0 = 0 := by simp [affAct_apply, q]
  have hO (g : _) : Set.MapsTo (affAct 𝔞 (q g).a) {0}ᶜ {0}ᶜ := fun _ => ((Homeomorph.injective _).ne_iff' (q0 g)).2
  have hj (g : _) : Set.MapsTo (yAct 𝔞 𝔟 (q g).a) (j ⁻¹' Ω) (j ⁻¹' Ω) := fun y m => show j (yAct 𝔞 𝔟 ⟨0, g.a.γ⟩ y) ∈ Ω from eqv _ y ▸ hΩ _ m
  let π (b : Bool) : JoinLabel E J := cond b none (some none)
  have vπ (S : _) : vs (π '' S) = ∅ := by ext; simp [vs, π]
  let B := (join D ω q hO (symRep q _ hj)).res π (by rintro _ (_ | _) <;> rfl)
  have me := join_means (D := D) (ω := ω) q hO _ hj
  have mB {S f} (m : f ∈ B.car S) := (mem_join D ω q hO B.ρ).1 m
  have reg {S f} (m : f ∈ B.car S) : ∃ m, ps m = f 0 := (lam_empty (E := E)).le (D.apply_mem_Lam_of_mem_Oh (vπ S ▸ (mB m).1) 0)
  obtain ⟨c, s, ec⟩ : ∃ c, B.IsSph (Pic.comap Sym.lin L) (n + 1) c ∧ ∀ l f, c l f = Z (l.map (Prod.map q π)) (toSc f.1) := by
    have s := (h.sph q hO hz).pull (Y := B) (q := .id _) (π := π) (a := SchwartzSubmodule₂.incl fun y m => (su y m).1) (b := .id _)
      ⟨by rintro _ (_ | _) <;> rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => id⟩ ⟨me.1, me.2, fun _ => me.3 _⟩ (fun _ => rfl) fun _ _ => rfl
    rw [Pic.comap_id] at s
    exact ⟨_, s, fun l f => congrArg₂ Z List.map_map (Subtype.ext (toSc_val (isSch f)).symm)⟩
  let A : CarrierData k _ Bool _ _ := ⟨1, B.ρ, B.σ, fun S => if false ∈ S then B.car S else ⊥, fun g S T l => by
    split_ifs with x y; exacts [B.map_mem g l, (y (l x)).elim, by simp, by simp]⟩
  have le (S : _) : A.car S ≤ B.car S := by simp only [A]; split_ifs; exacts [le_rfl, bot_le]
  have qi : A.IsCarriedQuasiIso B id (.id _) := CarrierData.Hom.quasiIso_of_surjective_of_exact (D := fun S => within k _ {y | false ∉ S ∧ j y ∈ Ω})
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun S => by rw [Set.image_id]; exact le S⟩ surjective_id
    (fun S => by
      by_cases m : false ∈ S
      · exact .inr ⟨AddSubgroup.ext fun f => ⟨fun h => Subtype.ext (funext fun y => h y (·.1 m)), fun (e : f = 0) => e ▸ zero_mem _⟩, (if_pos m).ge⟩
      · exact .inl ⟨top_unique fun f _ y n => f.2.2.2 y (n ⟨m, ·⟩), if_neg m⟩)
    (ex_tame p q (fun _ _ => rfl) rfl (fun _ _ => rfl) ⟨fun S T l => within_mono fun _ => And.imp_left (mt (@l _)),
      fun g _ S f m y n => mul_eq_zero_of_right _ (m _ fun h => n ⟨by simpa [B] using h.1, (yAct 𝔞 𝔟 (q g).a).apply_symm_apply y ▸ hj g h.2⟩)⟩
      fun S y m => by
        obtain ⟨ξ, c, -, ne⟩ := (su y m.2).2
        exact ⟨ξ, c, fun f k => (ambientTwistedRep_twist ω ξ c f).trans (D.twist_fix ξ c (by simp [vπ]) ((mB k).2.1 (by simpa [π] using m.1))), ne⟩)
  replace s : A.IsSph (Pic.comap Sym.lin L) (n + 1) c := by
    refine qi.sph ⟨me.1, me.2, fun S => by simp only [A]; split_ifs; exacts [me.3 _, inferInstance]⟩ .id ⟨s.tot.1, s.tot.2, fun l f => ?_, s.tot.4⟩ s.closed
      (by convert s; funext l f; simp [EisensteinKronecker₂.pull_apply])
    simp only [A]; split_ifs with m
    · exact s.tot.3 l f
    refine (ec l f).trans (h.supp _ _ (by simpa [labels_map_prodMap, π] using m) fun y ne => off_anti ((congrArg vs (labels_map_prodMap ..)).trans (vπ _)).le (su y ?_).2)
    rw [toSc_val (isSch f)] at ne; exact by_contra fun n => ne (f.2.2.2 y n)
  let C : CarrierData k (GL J E) Bool _ k := ⟨1, B.ρ.comp Sym.ofGeneralLinear, (Algebra.lmul k k : k →* Module.End k k).comp ω, fun S => if S = .univ then ⊤ else ⊥, fun g S T l => by
    split_ifs with x y; exacts [fun _ => id, (y (Set.eq_univ_of_subset l x)).elim, fun _ _ => trivial, fun _ => mul_eq_zero_of_right (ω g)]⟩
  replace s := s.pull (Y := C) (q := Sym.ofGeneralLinear) (π := id) (a := .id _) (b := ev0) ⟨fun _ _ => rfl, fun _ _ => rfl, fun γ f m => by
      obtain ⟨m, e⟩ := reg (le _ m)
      change massPs (ambientTwistedRep 𝔞 𝔟 ω (Sym.ofGeneralLinear γ) f 0) = ω γ * massPs (f 0)
      simp [ambientTwistedRep_gl, glAmbientAction, ← e, glPs, Meas.mass_apply, continuous_const], fun S f m => by
      rw [Set.image_id] at m
      by_cases x : false ∈ S
      swap; rw [show f = 0 from (if_neg x : A.car S = ⊥).le m, map_zero]; exact zero_mem _
      by_cases y : true ∈ S
      · exact (if_pos (Set.eq_univ_of_forall (Bool.forall_bool.2 ⟨x, y⟩)) : C.car S = ⊤).ge Submodule.mem_top
      · simp [ev0, ((mB (le _ m)).2.2.1 (by simpa [π] using y)).1.2.2 0 (· rfl)]⟩
    ⟨fun _ => me.1 _, fun γ => IsMean₂.mul.right (ω γ), fun S => by simp only [C]; split_ifs <;> infer_instance⟩ .id fun v m => evalZero_mean v fun i => reg (le _ (m i))
  rw [← Pic.comap_comp, show Pic.comap (Sym.lin.comp Sym.ofGeneralLinear) L = L from Pic.comap_id L] at s
  let u : SchwartzSubmodule₂ (ZMod p) (ZMod p) Ω →+ SchwartzSubmodule₂ k k (j ⁻¹' Ω) := (SchwartzSubmodule₂.comap j.isClosedEmbedding fun _ => id).comp (SchwartzSubmodule₂.cast k 1)
  refine (Fam.Spherical.pull' (s.prism rfl fun _ h => if_neg h) (E := schwartzBarResolution p a Ω hΩ) (π := id) (.strict (fun _ => u) (fun _ _ => rfl) (fun _ _ _ _ => id)
    (fun _ _ _ f _ (e : f = 0) => (congrArg u e).trans u.map_zero) (fun _ => u.map_add) (fun (γ : GL J E) f => Subtype.ext (funext fun y => ?_))
    fun _ v => Subtype.ext (funext fun y => IsMean₂.smul.left (1 : k) fun i => (v i).1 (j y)))).congr fun _ l _ f _ => ?_
  · refine .trans (congrArg (f.1 · • (1 : k)) (?_ : (a γ).symm (j y) = j ((yAct 𝔞 𝔟 ⟨0, γ⟩).symm y))) (one_mul _).symm
    rw [Homeomorph.symm_apply_eq, ← eqv, Homeomorph.apply_symm_apply]
  · conv_rhs => rw [← l.map_id, prism_nat (e := (·, false)) (e' := (·, true)) (g := Prod.map id π) (by intro; rfl) (by intro; rfl)]
    simp only [List.map_id, EisensteinKronecker₂.pull_apply, ec, List.map_map]; rfl

variable {𝔠 : Type} [AddCommGroup 𝔠] [Module E 𝔠] [TopologicalSpace 𝔠] [Tate 𝔠] [ContinuousConstSMul E 𝔠]

theorem IsSq.alpha {z Z} (h : IsSq D ω z Z) (hz : (cube 𝔟 ω).IsSph (Pic.comap Heis.lin L) n z) (e : Fin n ≃ J) (r : IsRes E (residue z e))
    (i : 𝔠 →L[E] 𝔟) (pr : C(𝔟, 𝔠)) (li : LeftInverse pr i) (ch : ∀ l, (∀ ξ : AddChar (J → 𝔟) k, Continuous ξ → ξ l = 1) ↔ ∃ l', i ∘ l' = l) :
    ∃ c, OnTorus (yAct 𝔞 𝔠) n c ∧ (schwartzBarResolution p (yAct 𝔞 𝔠) .univ).Spherical (chr p (ω.comp TwistedAffineMap.lin)) (Pic.comap TwistedAffineMap.lin L) n fun _ => c := by
  let σ : Representation k (Sym E 𝔟 k J) k := (Algebra.lmul k k : k →* Module.End k k).comp (ω.comp Sym.lin)
  have mσ (g : _) : IsMean p (σ g) := IsMean₂.mul.right (ω _)
  have con {f} (m : f ∈ (whole D ω).car (.range fun _ : Unit => none)) : ∃ c : k, algebraMap k _ c = f := by
    have := R_mono D (b := ∅) (by simp [vs, Set.ext_iff]) (((mem_join ..).1 m).2.1 (by simp))
    exact Algebra.mem_bot.1 (by simpa [Arr.R] using this)
  obtain ⟨y, s, ey⟩ : ∃ y, (plain (whole D ω).ρ σ).IsSph (Pic.comap Sym.lin L) n y ∧ ∀ l f, y l f = massPs (Z (l.map (·.1, none)) f 0) := by
    have s := (h.sph (.id _) (O := .univ) (fun _ _ => id) hz).pull (Y := plain (whole D ω).ρ σ) (q := .id _) (π := fun _ => none)
      (a := .id _) (b := ev0) ⟨fun _ _ => rfl, fun _ _ => rfl, fun g f m => by obtain ⟨c, rfl⟩ := con m; simp [ev0, ambientTwistedRep_apply, σ], fun _ _ _ => trivial⟩
      (plain_means (join_means ..).1 mσ) .id fun v m => evalZero_mean v fun i => (con (m i)).elim fun c e => ⟨_, (ps.commutes c).trans (congrFun e 0)⟩
    rw [Pic.comap_id] at s
    exact ⟨_, s, fun l f => congrArg (fun l => massPs (Z l f 0)) List.map_map⟩
  let j : (J → 𝔞) × (J → 𝔠) → (J → 𝔞) × (J → 𝔟) := fun y => (y.1, fun t => i (y.2 t))
  let j' : (J → 𝔞) × (J → 𝔟) → (J → 𝔞) × (J → 𝔠) := fun y => (y.1, fun t => pr (y.2 t))
  have lj : LeftInverse j' j := fun y => by simp [j, j', li _]
  have cj : Continuous j' := by fun_prop
  have em := lj.isClosedEmbedding cj (by fun_prop)
  let a : SchwartzSubmodule₂ k k .univ →+ SchwartzSubmodule₂ k k .univ := SchwartzSubmodule₂.comap em fun _ => id
  let X := plain (scRep ((yAct 𝔞 𝔠).comp Sym.aff) (.trivial k _ k) .univ) σ
  have φ : X.Hom (plain (whole D ω).ρ σ) (.id _) id a (.id _) := ⟨fun _ _ => rfl, fun g f => Subtype.ext (funext fun y => by
    have : (yAct 𝔞 𝔟 g.a).symm (j y) = j ((yAct 𝔞 𝔠 g.a).symm y) := by ext <;> simp [yAct_symm, j, mat_apply, form_apply]
    change g.ξ ((yAct 𝔞 𝔟 g.a).symm (j y)).2 * f.1 ((yAct 𝔞 𝔟 g.a).symm (j y)) = _
    rw [this, (ch (j _).2).2 ⟨_, rfl⟩ _ g.cont]; exact one_mul _), fun _ _ _ => rfl, fun _ _ => id⟩
  have ker : within k .univ (Set.range j)ᶜ = a.ker := AddSubgroup.ext fun f => ⟨fun h => Subtype.ext (funext fun y => h _ (· ⟨y, rfl⟩)),
    fun (h : a f = 0) y n => by obtain ⟨y, rfl⟩ := not_not.1 n; exact congrArg (·.1 y) h⟩
  have qi := φ.quasiIso_of_surjective_of_exact (D := fun _ => within k .univ (Set.range j)ᶜ) (fun f => by
      obtain ⟨K, c, l⟩ := Tate.large _ (IsCompact.image f.2.2.1 em.continuous)
      refine ⟨_, Subtype.ext (funext fun y => (congrFun (toSc_val ((isSch_cs c 0).mul ((isSch f).1.comp cj))) (j y)).trans ?_)⟩
      by_cases z : f.1 y = 0
      exacts [by simp [lj y, z], by simp [lj y, cs_zero (l ⟨y, subset_tsupport _ z, rfl⟩)]]) (fun _ => .inr ⟨ker, le_rfl⟩)
    (ex_tame p (.id _) (fun _ _ => rfl) rfl (fun _ _ => rfl) ⟨antitone_const, fun g _ _ f m => ker.ge ((φ.ρ g f).trans (by rw [show a f = 0 from ker.le m, map_zero]))⟩
      fun _ y m => by
        obtain ⟨ξ, c, ne⟩ := not_forall₂.1 fun h => m (((ch y.2).1 h).elim fun l e => ⟨(y.1, l), Prod.ext rfl e⟩)
        exact ⟨ξ, c, by simp [σ], ne⟩)
  obtain ⟨c, b, tc, cl, tb, eq⟩ := qi.surj y s.tot s.closed
  have sc := qi.sph (plain_means (fun _ => scRep_mean .id) mσ) (fun _ => rfl) tc cl (eq ▸ s.sub_cob tb)
  obtain ⟨t, f, fix, ne⟩ := h.exists_torus e r
  let T (v : J → E) : Sym E 𝔟 k J × Unit := (Sym.ofAff ⟨v, 1⟩, ())
  let K : _ →+ k := .mk' (fun f => Kron.kuhn (fun l => c (l.map T) f) fun S => ∑ i ∈ S, t i) fun _ _ => by simp only [tc.add, Kron.kuhn_add]
  replace ne : K (a f) ≠ 0 := by
    have (l : _) : c l (a f) = y l f - cob (b · f) l := by simpa [EisensteinKronecker₂.pull_apply, cob_apply] using congrFun₂ eq l f
    simp only [K, AddMonoidHom.mk'_apply, this, Kron.kuhn_sub, cob_map, ey, List.map_map]
    rw [torus_cob (b := fun l => b (l.map T) f) t (tb.nil f) fun i l => ?_, sub_zero]
    · exact (Kron.kuhn_map _ _ fun s => massPs (Z s f 0)).trans_ne ne
    refine ((congrArg₂ b ?_ (fix i).symm).trans (tb.inv _ (l.map T) f)).trans (by simp [σ])
    simp only [List.map_map]
    exact List.map_congr_left fun v _ => Prod.ext ((congrArg Sym.ofAff (by ext1 <;> simp)).trans (map_mul Sym.ofAff ⟨t i, 1⟩ ⟨v, 1⟩)) rfl
  replace fix (i y) : (a f).1 (yAct 𝔞 𝔠 ⟨t i, 1⟩ y) = (a f).1 y :=
    (congrArg (·.1 (yAct 𝔞 𝔠 ⟨t i, 1⟩ y)) ((congrArg a (fix i)).symm.trans (φ.ρ _ f)) :).trans (congrArg (a f).1 ((yAct 𝔞 𝔠 ⟨t i, 1⟩).symm_apply_apply y))
  generalize a f = g at ne fix
  obtain ⟨v, w, ew, ne⟩ : ∃ (v : k) (w : SchwartzSubmodule₂ (ZMod p) (ZMod p) .univ), w.1 = (g.1 ⁻¹' {v}).indicator 1 ∧ K (SchwartzSubmodule₂.cast k v w) ≠ 0 := by
    by_contra! h
    exact ne (SchwartzSubmodule₂.mem_of_fibres p (B := K.ker) g fun v _ => h v)
  refine ⟨fun l f => c ((l.map Sym.ofAff).map (·, ())) (SchwartzSubmodule₂.cast k v f), ⟨t, w, fun i y => by simp [ew, Set.indicator_apply, fix], ?_⟩, ?_⟩
  · rw [← Kron.kuhn_map _ fun v => (⟨v, 1⟩ : TwistedAffineMap dual)]; simp only [List.map_map]; exact ne
  have := Fam.Spherical.pull sc.plain (E := schwartzBarResolution p (yAct 𝔞 𝔠) .univ) (w := Sym.ofAff.toFunctor) (π := Sym.ofAff) (.strict (fun _ => SchwartzSubmodule₂.cast k v)
    (map_mul Sym.ofAff) (fun _ _ _ _ => id) (fun _ _ _ f _ (e : f = 0) => (congrArg _ e).trans (map_zero _)) (fun _ => map_add _) (fun _ _ => rfl) fun _ => scMul_mean.left v)
  rw [← OrientedSphereDiagram.comap_comp] at this; exact this

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
