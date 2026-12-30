import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Centre.ScalarActions
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Operators
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexLimit
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical ArtinAllFields.Cx.Lc
namespace ArtinAllFields.EF.Sh.CentralScalarChains
open CategoryTheory Ch _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc ExactFreeChains
variable {p N e : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)} {q : Pl K}
  {z : (Af K)ˣ}

variable (N) in
def sca : (Af K)ˣ →* GA K N := Cx.diag.comp (Pi.constMonoidHom _ _)

variable (N X) in
def ctr : (Af K)ˣ →* GA K N := X.nat.comp (sca N)

theorem val_scalar₂ : (sca N z).val = Matrix.diagonal fun _ => z.val := rfl
theorem scalar_comm₂ (z : (Af K)ˣ) (a) : sca N z * a = a * sca N z := Units.ext (Matrix.scalar_commute z.val (Commute.all _) a.val)
theorem ctr_eq_sca_mix : ctr N X z = sca N (mix X.P (z⁻¹, z)) := nat_diag ..
theorem ctr_mul_comm (z a) : ctr N X z * a = a * ctr N X z := by rw [ctr_eq_sca_mix, scalar_comm₂]
theorem part_scalar₂ : part S (sca N z) = sca N (part S z) := part_diag ..
theorem part_ctr_eq_ctr_part : part S (ctr N X z) = ctr N X (part S z) := (Side.nat_part ..).symm.trans (congrArg X.nat part_scalar₂)

theorem part_unif {T : Set (Pl K)} (h : q ∈ T) : part T (unif q) = unif q := by rw [unif, part_part, Set.inter_eq_right.2 (by simpa)]

theorem ctr_part_eq_sca_of_not_wild (h : ∀ v ∈ S, v ∉ wild p K) : ctr N X (part S z) = sca N (part S z) := ctr_eq_sca_mix.trans <| congrArg _ <| idele_ext fun v => by
  by_cases m : v ∈ S
  · simp [show v ∉ X.P from fun k => h v m (let ⟨_, _, _, _, e⟩ := X.quad; (e.le k).1)]
  · simp [m]

theorem orbit_central {G : Type} [Group G] (J : Subgroup G) {g : G} (h : ∀ a, g * a = a * g) : MulAction.orbit J (g : G ⧸ J) = {(g : G ⧸ J)} :=
  Set.range_eq_singleton fun j => (congrArg _ (h j).symm).trans (QuotientGroup.mk_mul_of_mem g j.2)

theorem coef_unit (lev : IsLev p S) {π : Submodule R (GA K N → W)} {f} (m : f ∈ coef S (cong p K N) π) {u} (h : u ∈ cong 1 K N) (a) :
    f (a * part Sᶜ u) = f a := by
  simpa [part_part] using m.2.1 _ (part_mem_cong_of_tame (T := Sᶜ) (fun _ a b => a (lev.wild b)) h) a

theorem scalar_mem_cong (h : IsSUnit S z) : sca N (part Sᶜ z) ∈ cong 1 K N := by
  have (z : (Af K)ˣ) (h : IsSUnit S z) (i j : Fin N) : (sca N (part Sᶜ z)).val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := by
    rw [val_scalar₂, Matrix.diagonal_apply]
    refine ite_mem.2 ⟨fun _ => ?_, fun _ => zero_mem _⟩
    simpa using (exists_eq_mul (p := 1) (x := (part Sᶜ z).val)).2 fun v => by by_cases m : v ∈ S <;> simp [valuation_part, m, h v]
  rw [mem_cong_one, ← map_inv, ← map_inv]
  exact ⟨this z h, this _ fun v m => by simp [h v m]⟩

variable (N q) in
def topCoefficient : ℤ := (-1) ^ N * Ideal.absNorm q.asIdeal ^ N.choose 2

theorem heckeP_top (lev : IsLev p S) (hq : q ∉ S) {π : Submodule R (GA K N → W)} {f} (m : f ∈ coef S (cong p K N) π) :
    heckeP q N f = (topCoefficient N q : R) • fun a => f (sca N (unif q)⁻¹ * a) := by
  rw [Int.cast_smul_eq_zsmul]
  suffices heckeT q N f = fun a => f (sca N (unif q)⁻¹ * a) by rw [← this]; rfl
  funext a
  have : (Cx.diag fun _ => (unif q)⁻¹) = sca N (unif q)⁻¹ := rfl
  simp only [heckeT, le_rfl, if_true, Fin.is_lt, this, orbit_central _ (scalar_comm₂ _), finsum_mem_singleton]
  obtain ⟨⟨_, u, h, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul ((cong 1 K N).map (part {q})) (sca N (unif q)⁻¹)
  rw [e, scalar_comm₂ _ a, ← mul_assoc, ← coef_unit lev m (part_mem_cong (T := {q}) h) (a * _), part_part, Set.inter_eq_right.2 (by simpa)]

variable [Fact p.Prime]

theorem hecke_pow (lev : IsLev p S) (hq : q ∉ S) (C : X.Coef N R S) {s f} (m : f ∈ (sy C).sub s) :
    (Oper.hecke X S q N ^ e : Oper N R X S).ch C ((sy C).of s f) = (topCoefficient N q : R) ^ e • (sy C).of s fun a => f (sca N ((unif q)⁻¹ ^ e) * a) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have k := BorelIwasawa.coef_left m (sca N ((unif q)⁻¹ ^ e))
    rw [pow_succ', map_mul, Pi.mul_apply, Module.End.mul_apply, ih, map_smul, Oper.ch_hecke_eq_hecke_sy lev hq, hecke_of lev hq C N k, heckeP_top lev hq k,
      ((sy C).isCo_of.lin s).smul _ _ (BorelIwasawa.coef_left k _)]
    simp only [pow_succ, mul_smul, map_mul, mul_assoc]

open CapAux ArtinSoluble.Z.K in
variable (N R X S) in
theorem exists_move (γ : GeneralLinearOver K N) (z : ∀ a, γ * a = a * γ) (fl : ∀ v : SubspaceFlagVertex K N, (γ • v).fl = v.fl) :
    ∃ Z : Oper N R X S, (Z - 1).Null ∧ ∀ C s, ∀ f ∈ (sy C).sub s, Z.ch C ((sy C).of s f) = (sy C).of (s.map (γ • ·)) f := by
  have v (C : X.Coef N R S) : (sy C).Valid := X.valid_sys
  have sh (s : List (SubspaceFlagVertex K N)) (F) : Shares (s.map (γ • ·)) F ↔ Shares s F := by simp [Shares, fl]
  have sh' (s : List (SubspaceFlagVertex K N)) (F) : Shares (s.map (γ • ·) ++ s) F ↔ Shares s F := List.forall_mem_append.trans (and_iff_right_of_imp (sh s F).2)
  have nu (C : X.Coef N R S) {s t} (h : ∀ F, Shares t F ↔ Shares s F) : (sy C).null s = (sy C).null t :=
    congrArg (vanish R C.W) (by simp only [Side.alive, h])
  have h (C : X.Coef N R S) : (sy C).IsMap (sy C) id (γ • ·) id :=
    ⟨fun a i => by change γ • a • i = a • γ • i; rw [smul_smul, z, mul_smul], fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id,
      fun s _ _ _ n => (nu C (sh s)).le n⟩
  have co (C : X.Coef N R S) : (sy C).IsCo fun s a => prism id (γ • ·) ((sy C).of · a) s :=
    .of_comb (v C) (fun _ => rfl) fun s _ g r a b x ⟨ha, hb, z, m, n, u⟩ =>
      prism_comb id (γ • ·) ((sy C).act g) ((sy C).act g) (fun _ => rfl) ((h C).act g) r (s.map (γ • ·) ++ s) s (by simp +contextual) fun t =>
        (sy C).isCo_of.comb (v C) (show (sy C).Comb (s.map (γ • ·) ++ s) g r a b x from ⟨ha, hb, z, m, (nu C (sh' s)).le n, u⟩)
  have mo {C C' : X.Coef N R S} {φ} (k : (sy C).IsMap (sy C') id id φ) {s f} (m : f ∈ (sy C).sub s) (t) :
    (sy C).map (sy C') id φ ((sy C).of t f) = (sy C').of t (φ f) := by rw [k.map_of (s := t) m, List.map_id]
  have e := Oper.chainMap_of (T := fun C : X.Coef N R S => (sy C).map (sy C) (γ • ·) id) (fun C => (h C).isHom (v C) (v C)) fun C C' φ k _ =>
    Sys.hom_ext fun s ne f m => by simp only [LinearMap.comp_apply, mo k m, (h C).map_of m, (h C').map_of (s := s) (k.sub s ne f m), id]
  refine ⟨_, Oper.null_sub.2 ⟨fun C => (sy C).desc fun s a => prism id (γ • ·) ((sy C).of · a) s, fun C C' φ k _ => Sys.hom_ext fun s ne f m => ?_,
    fun C => ⟨?_, fun x => ?_⟩⟩, fun C s f m => (LinearMap.congr_fun (congrFun e C) _).trans ((h C).map_of m)⟩
  · simp only [LinearMap.comp_apply, mo k m, (co C).desc_of m, (co C').desc_of (s := s) (k.sub s ne f m), map_prism]
  · exact fun n _ => Sys.mem_of_deg _ fun s a m _ => by rw [(co C).desc_of m]; exact prism_mem fun t _ l => Sys.of_mem (by omega)
  · rw [e, map_one]
    induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add] at a b ⊢; rw [add_sub_add_comm, a, b]; abel
    | of s a m =>
      simp only [(co C).desc_of m, (co C).desc_d (v C) m, (h C).map_of m]
      rw [cob_prism, map_prism]
      simp [fun t => (v C).d_of (s := t) m]

theorem exists_scalar (u : Kˣ) : ∃ γ : GeneralLinearOver K N, (∀ a, γ * a = a * γ) ∧ (∀ v : SubspaceFlagVertex K N, (γ • v).fl = v.fl) ∧ rat γ = sca N (princ u) := by
  refine ⟨.scalar _ u, fun a => Units.ext (Matrix.scalar_commute u.val (Commute.all _) a.val), fun v => ?_, Units.ext (Matrix.diagonal_map (map_zero _))⟩
  have (F : CoordSubspace K N) : CoordSubspace.move (.scalar _ u) F = F :=
    .trans (congrArg F.map (LinearMap.ext fun x => by simp)) ((Submodule.map_smul .id F u.val u.ne_zero).trans F.map_id)
  change (Vx.map _ _ v).fl = _
  simp only [Vx.map, this, Set.image_id']

theorem Acts.hecke {V : RepCochainComplex R (GA K N)} {t c : R} {u : Kˣ} (h : Acts V t c (ctr N X (part S (princ u)))) (lev : IsLev p S) (hq : q ∉ S)
    (un : IsSUnit S (unif q ^ e * princ u)) {A} (hA : X.IsSupp S A) :
    ArtinAllFields.OperatorCalculus.Htpy (t • (totMap ((Oper.hecke X S q N ^ e : Oper N R X S).nat (idRel N R S) A)).app V) ((t * (topCoefficient N q ^ e * c)) • 𝟙 _) := by
  obtain ⟨γ, z, fl, eγ⟩ := exists_scalar (N := N) u
  obtain ⟨Z, nu, eZ⟩ := exists_move N R X S γ z fl
  obtain ⟨φ, hφ, eφ⟩ := (h.smul (topCoefficient N q ^ e : R)).htpy
  have eT := @hecke_pow p N e K R _ _ _ X S q _ lev hq
  generalize (Oper.hecke X S q N ^ e : Oper N R X S) = T at eT ⊢
  generalize (topCoefficient N q ^ e : R) = r at eT eφ ⊢
  let Φ := chains X S (idRel N R S) A
  have key (n) : t • (T.nat (idRel N R S) A).app (V.X n) = (Φ.map (φ.f n) + (t * (r * c)) • 𝟙 _) ≫ (Z.nat _ A).app _ := by
    let C : X.Coef N R S := ⟨V.X n, indSub (idRel N R S) (V.X n), A, hA⟩
    have k : (sy C).IsMap (sy C) id id ((φ.f n).hom ∘ ·) := isMap_sysOf X S _ (φ.f n) le_rfl
    have : t • T.ch C = Z.ch C ∘ₗ ((sy C).map _ id ((φ.f n).hom ∘ ·) + (t * (r * c)) • 1) := Sys.hom_ext fun s ne f m => by
      have m₁ := BorelIwasawa.coef_left m (sca N ((unif q)⁻¹ ^ e))
      have m₂ := BorelIwasawa.coef_left m₁ (X.emb γ)⁻¹
      have l := (sy C).isCo_of.lin (s.map (γ • ·))
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, Module.End.one_apply, map_add, map_smul, eT C m, k.map_of m, List.map_id,
        eZ C s _ m, eZ C s _ (k.sub s ne f m)]
      rw [← (sy C).isCo_of.inv γ s _ m₁ m₂, smul_smul, add_comm, ← l.comb _ m (k.sub s ne f m)]
      refine (l.smul _ _ m₂).symm.trans (congrArg _ (funext fun a => ?_))
      suffices f (sca N ((unif q)⁻¹ ^ e) * ((X.emb γ)⁻¹ * a)) = (V.X n).ρ (ctr N X (part S (princ u))) (f a) by
        simp only [Pi.smul_apply, Pi.add_apply, Function.comp, eφ, this]; module
      have ty (a) : f a = (V.X n).ρ (ctr N X (part S (princ u))) (f (a * ctr N X (part S (princ u)))) := by
        simpa [part_ctr_eq_ctr_part] using ((m.1 a).1 (ctr N X (princ u), ctr N X (part S (princ u)), 1) ⟨part_ctr_eq_ctr_part, rfl⟩ 1).symm
      have em : X.emb γ = ctr N X (part S (princ u)) * sca N (part Sᶜ (princ u)) := by
        rw [← ctr_part_eq_sca_of_not_wild (X := X) (S := Sᶜ) fun _ a b => a (lev.wild b), ← map_mul, part_mul_compl]; exact congrArg X.nat eγ
      rw [← coef_unit lev m (scalar_mem_cong un), ty, em, part_scalar₂, part_part, Set.inter_self, map_mul (part Sᶜ), map_pow (part Sᶜ), part_unif (T := Sᶜ) hq]
      congr 2
      simp only [ctr_eq_sca_mix, mul_assoc, ← (sca N).map_mul, ← (sca N).map_inv, ← scalar_comm₂ _ a]
      simp only [← mul_assoc, ← (sca N).map_mul, mul_eq_right]
      refine .trans (congrArg _ (Additive.ofMul.injective ?_)) (sca N).map_one
      simp only [ofMul_mul, ofMul_inv, inv_pow, ofMul_one]; abel
    have on (T : Oper N R X S) : (T.nat (idRel N R S) A).app (V.X n) = T.1 C := dif_pos hA
    rw [on, on]
    refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    have := LinearMap.congr_fun this ((dg C).val i x)
    rw [LinearMap.smul_apply, Oper.chainMap_val, LinearMap.comp_apply, LinearMap.add_apply, ← IsDifferentialGraded.val_toHom (dg C) (dg C) (k.isHom X.valid_sys X.valid_sys)] at this
    exact this.trans (Z.chainMap_val C i (((Φ.map (φ.f n) + (t * (r * c)) • 𝟙 _).f i).hom x))
  obtain ⟨a⟩ := tot_htpy (Φ := Φ) hφ
  obtain ⟨b⟩ := NaturallyHomotopic.tot (V := V) (Tot.naturallyHomotopic_of_null_sub (𝔅 := idRel N R S) (A := A) (h := nu))
  refine ⟨((Homotopy.ofEq ?_).trans ((a.add (.refl ((t * (r * c)) • 𝟙 _))).comp b)).trans (.ofEq ?_)⟩
  · refine HomologicalComplex.hom_ext _ _ fun n => tot_ext fun a b _ => ?_
    simpa [Φ] using congrArg (·.f b ≫ totOf Φ V a b n) (key a)
  · rw [Tot.nat_one (h := hA)]
    exact HomologicalComplex.hom_ext _ _ fun n => tot_ext fun a b _ => by simp [Φ]

end ArtinAllFields.EF.Sh.CentralScalarChains
