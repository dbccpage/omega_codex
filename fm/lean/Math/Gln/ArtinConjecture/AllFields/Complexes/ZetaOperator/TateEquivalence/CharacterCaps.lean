import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.TateEquivalence.CyclicDescent
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.TateEquivalence.Pushouts
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Zeta.Tate
open Ch Sys
variable {Λ R Γ G I A : Type} [CommRing Λ] [CommRing R] [Group Γ] [Group G] [AddCommGroup A] [Module Λ A] {Φ : Sys Λ Γ I A} {χ : G →* Λˣ}
  {T H H' U : Subgroup G} {π : I → G} {g : ℕ} {c : List I → A → Λ}

variable (χ T) in
@[simps] def chS : Sys Λ T G Λ := ⟨(·.1 * ·), fun u c => χ u * c, ⊤, ⊥⟩

theorem valid_chS : (chS χ T).Valid := by
  constructor
  case lin => exact fun γ => (LinearMap.mulLeft Λ _).isLinear
  all_goals simp [mul_assoc]

theorem projective_chS : Module.Projective Λ (chS χ T).Ch := valid_chS.projective fun _ _ =>
  .of_equiv' ((Submodule.quotEquivOfEqBot _ (Submodule.ker_subtype (⊤ : Submodule Λ Λ))).trans Submodule.topEquiv).symm

variable (χ T) in
structure IsRes [Fintype T] (a : Λ →+* R) : Prop where
  one : ∀ γ ∈ T, a (χ γ) = 1
  norm : ∃ (j : R →+ Λ) (ψ : Λ →+ R), LeftInverse a j ∧ ∀ x, ∑ γ : T, χ γ * j (ψ (χ γ.1⁻¹ * x)) = x

theorem IsRes.resolves [Fintype T] {a : Λ →+* R} (r : IsRes χ T a) {f} (h : Φ.IsCocycle (chS χ T) f π g c) (v : Φ.Valid)
    (deg : ∀ s, s.length ≠ g + 1 → ∀ x ∈ Φ.sub s, c s x = 0) : ∃ ε : (chS χ T).Ch →ₛₗ[a] R, (∀ x, ε (d x) = 0) ∧ (∀ n ≠ 0, ∀ x ∈ DifferentialGrading.X n, ε x = 0) ∧
      (∀ x, ε x = 0 → d x = 0 → ∃ y, d y = x) ∧ ∀ s, ∀ x ∈ Φ.sub s, ε (Φ.cap _ π g c (of _ s x)) = a (c s x) := by
  have w : (chS χ T).Valid := valid_chS
  obtain ⟨ε, e⟩ : ∃ ε : (chS χ T).Ch →ₛₗ[a] R, ∀ s x, ε (of _ s x) = if s.length = 1 then a x else 0 := by
    let := a.toAlgebra
    have co : (chS χ T).IsCo fun s x => if s.length = 1 then a x else 0 :=
      ⟨by simp, fun s => ⟨by simp [ite_add_zero], by simp [RingHom.smul_toAlgebra]⟩, by simp, by simp +contextual [r.one]⟩
    let F := (chS χ T).desc fun s x => if s.length = 1 then a x else 0
    exact ⟨⟨F.1, F.2⟩, fun _ _ => co.desc_of trivial⟩
  refine ⟨ε, fun x => ?_, fun n z x => mem_of_deg ε (S := ⊥) fun s x _ l => (e s x).trans (if_neg (by omega)), fun x z cy => ?_, fun s x m => ?_⟩
  · refine Ch.ind (fun s x m => ?_) (by simp +contextual) x
    simp only [w.d_of m, ArtinSoluble.Z.K.map_cob, e]
    rcases s with _ | ⟨_, _ | ⟨_, s⟩⟩ <;> simp [ArtinSoluble.Z.K.cob_cons]
  · obtain ⟨j, ψ, aj, n⟩ := r.norm
    obtain ⟨H, -, k⟩ := contract w (S := ⊤) (fun _ => rfl) (fun _ => rfl) 1 (j.comp ψ) fun _ _ => trivial
    have n' (x) : ∑ γ : T, ψ (χ γ.1⁻¹ * x) = a x := by simpa [r.one, aj.eq] using congrArg a (n x)
    have key (x) : x - (d (H x) + H (d x)) = of _ [1] (j (ε x)) := by
      induction x using Ch.ind with
      | of s x _ =>
        simpa only [chS_ρ, AddMonoidHom.comp_apply, InvMemClass.coe_inv, n, ← map_sum j, n', e, apply_ite j, apply_ite (of _ _), map_zero, of_zero] using k s x trivial
      | add _ _ a b => simp only [map_add, ((chS χ T).isCo_of.lin _).add _ trivial _ trivial, ← a, ← b]; abel
    exact ⟨H x, .symm (by simpa [z, cy, sub_eq_zero] using key x)⟩
  · rw [h.cap_of v w m, e]
    by_cases l : s.length = g + 1
    · simp [l]
    · rw [if_neg (by simp; omega), deg s l x m, map_zero]

theorem quasiIso_cap_chS_bot {f} (h : Φ.IsCocycle (chS χ ⊥) f π g c) (v : Φ.Valid) (t : Φ.IsTrace g c ⊤) : IsQuasiIsomorphism (Φ.cap (chS χ ⊥) π g c) := by
  have r : IsRes χ ⊥ (.id Λ) := ⟨by simp, .id _, .id _, fun _ => rfl, fun x => by rw [Fintype.sum_subsingleton _ 1]; simp⟩
  obtain ⟨ε, εd, -, ex, k⟩ := r.resolves h v t.deg
  have e : Φ.desc c = ε ∘ₗ Φ.cap _ π g c := hom_ext fun s _ x m => (t.desc_of m).trans (k s x m).symm
  refine ⟨fun x y cy b => t.inj x cy (by simp [e, ← b, εd]), fun y cy => ?_⟩
  obtain ⟨x, cx, b⟩ := t.surj (ε y) trivial
  obtain ⟨z, k⟩ := ex (Φ.cap _ π g c x - y) (by simp [← b, e]) (by simp [(h.isHom v valid_chS).comm, cx, cy])
  exact ⟨x, z, cx, by rw [k]; abel⟩

theorem tate_const [Fintype T] {a : Λ →+* R} (r : IsRes χ T a) (P : Per Λ) (ker : ∀ x, a x = 0 ↔ P.s ∣ x) {ρ : T → A → A} {S : Submodule Λ A}
    {Φ : Sys Λ T G A} (eq : Φ = ⟨(·.1 * ·), ρ, fun _ => S, ⊥⟩) (v : Φ.Valid) (fr : P.Free Φ.Ch) (fr' : P.Free (chS χ T).Ch) {f c}
    (h : Φ.IsCocycle (chS χ T) f id g c) (deg : ∀ s, s.length ≠ g + 1 → ∀ x, c s x = 0) (even : Even g)
    {e : A} (me : e ∈ S) (ρe : ∀ γ, ρ γ e = (χ γ : Λ) • e) (l : A →ₗ[Λ] Λ) (le : l e = 1) (lρ : ∀ γ x, l (ρ γ x) = χ γ * l x)
    (φ : A →ₗ[Λ] A) (hφ : ∀ x ∈ S, φ x ∈ S ∧ ∑ γ, ρ γ (φ (ρ γ⁻¹ x)) = x - l x • e)
    {p : ℕ} [Fact p.Prime] (ch : (p : Λ) = 0) {ζ : G} (mζ : ζ ∈ T) (ζp : ζ ^ p = 1) {z : List (ZMod p) →₀ ℤ}
    (cyc : ∀ h : List (ZMod p) → ZMod p, h [] = 0 → (∀ s, h (s.map (· + 1)) = h s) → z.sum (fun s n => n * cob h s) = 0)
    (one : z.sum (fun s n => n * c (s.map (ζ ^ ·.val)) e) = 1) : IsQuasiIsomorphism (P.map (Φ.cap (chS χ T) id g c)) := by
  have w : (chS χ T).Valid := valid_chS
  have i : (chS χ T).IsMap Φ id id (· • e) := by
    subst eq
    exact ⟨fun _ _ => rfl, fun _ _ => ⟨by simp [add_smul], by simp [mul_smul]⟩,
      fun γ _ _ x _ => by rw [(v.lin _).map_smul]; simp [ρe, smul_smul, mul_comm], fun _ _ x _ => S.smul_mem x me, by simp⟩
  have j : Φ.IsMap (chS χ T) id id l := by
    subst eq
    exact ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, by simp [lρ], by simp, by simp +contextual⟩
  obtain ⟨k, comp⟩ := pull i h w v w
  refine .of_comp_right (f := P.map (Sys.map (chS χ T) Φ id (· • e))) (?_ : IsQuasiIsomorphism (P.map (Φ.cap (chS χ T) id g c ∘ₗ Sys.map (chS χ T) Φ id (· • e)))) ?_
    (P.hom (h.isHom v w).comm) (P.hom (i.isHom w v).comm)
  swap
  · have sub (s) : Φ.sub s = S := by rw [eq]
    obtain ⟨H, lin, n⟩ := contract v sub (by simp [eq]) 1 φ.toAddMonoidHom fun x m => (hφ x m).1
    refine fr.retract v.isDifferentialGraded₂ (i.isHom w v) (j.isHom v w)
      (Ch.ind (fun s x m => by rw [i.map_of m, j.map_of ((sub _).ge (S.smul_mem x me))]; simp [le]) (by simp +contextual))
      ⟨⟨H, H.map_add⟩, fun r => lin r (φ.map_smul r)⟩ fun x => ?_
    induction x using Ch.ind with
    | add _ _ a b => convert add_mem a b using 1; simp only [map_add]; abel
    | of s x m =>
      have mS := (sub s).le m
      have df : Φ.of s (x - l x • e) = Φ.of s x - Φ.of s (l x • e) := (Φ.isCo_of.lin s).lm.map_sub ⟨x, m⟩ ⟨_, (sub s).ge (S.smul_mem _ me)⟩
      rw [j.map_of m, i.map_of trivial, List.map_id, List.map_id, ← df, ← (hφ x mS).2, show ρ = Φ.ρ by rw [eq]]
      refine (congrArg (· ∈ DifferentialGrading.X 0) (n s x mS)).mpr ?_
      split_ifs
      exacts [of_mem rfl, zero_mem _]
  rw [comp]
  obtain ⟨ε, εd, ε0, ex, εc⟩ := r.resolves k w fun s n x _ => deg _ (by simpa) _
  let o (s : List (ZMod p)) := (chS χ T).of (s.map (ζ ^ ·.val)) 1
  let K := LinearMap.range (LinearMap.lsmul Λ (chS χ T).Ch P.s)
  suffices m : d (z.sum fun s n => n • o s) ∈ K from m.elim fun u m =>
    fr'.periodic w.isDifferentialGraded₂ (let ⟨_, _, h, _⟩ := r.norm; h.surjective) ((ker _).2 dvd_rfl) ε εd ε0 ex (k.isHom w w) even.natCast
      ⟨_, u, m.symm, by simp only [map_finsuppSum, map_zsmul, o, εc _ _ trivial]; simpa [map_finsuppSum] using congrArg a one⟩
  have inv (s : List (ZMod p)) : K.mkQ (o s) = K.mkQ (o (s.map (· + 1))) := by
    obtain ⟨t, ht⟩ := (ker (χ ζ - 1)).1 (by simp [r.one ζ mζ])
    refine (Submodule.Quotient.eq K).2 ⟨t • o (s.map (· + 1)), ?_⟩
    rw [LinearMap.lsmul_apply, smul_smul, ← ht, sub_smul, one_smul, sub_left_inj]
    refine (((isCo_of (chS χ T)).lin _).smul _ _ trivial).symm.trans (.trans ?_ (w.of_act ⟨ζ, mζ⟩ trivial))
    congr 1
    simp [ZMod.val_add, ← pow_eq_pow_mod _ ζp, ZMod.val_one, pow_succ']
  have sep (M : Type) [AddCommGroup M] [Module Λ M] (x : M) (h : ∀ l : M →+ ZMod p, l x = 0) : x = 0 :=
    have k (_ : Module (ZMod p) M) : x = 0 := (Module.forall_dual_apply_eq_zero_iff (ZMod p) x).1 fun l => h l.toAddMonoidHom
    k (AddCommGroup.zmodModule fun x => by rw [← Nat.cast_smul_eq_nsmul Λ, ch, zero_smul])
  refine K.ker_mkQ.le (sep _ _ fun l => .trans ?_ (cyc (fun s => l (K.mkQ (o s))) (by simp [o]) fun s => by rw [← inv]))
  simp only [map_finsuppSum, map_zsmul, o, w.d_of trivial, ArtinSoluble.Z.K.map_cob, ArtinSoluble.Z.K.cob_map, zsmul_eq_mul]

def Step (H H' : Subgroup G) : Prop := ∃ (le : H ≤ H') (Z : Type) (_ : Group Z) (q : H' →* Z), IsCyclic Z ∧ Infinite Z ∧ Ext (Subgroup.inclusion le) q

theorem exists_steps {M : Type} [AddCommGroup M] [Module.Finite ℤ M] (e : U →* Multiplicative M) (inj : Injective e) :
    ∃ T ≤ U, Relation.ReflTransGen Step T U ∧ Finite T ∧ ∀ x ∈ U, IsOfFinOrder x → x ∈ T := by
  have key (F : Finset (M →ₗ[ℤ] ℤ)) : ∃ T ≤ U, Relation.ReflTransGen Step T U ∧ ∀ x : U, x.1 ∈ T ↔ ∀ l ∈ F, l (e x).toAdd = 0 := by
    induction F using Finset.induction with
    | empty => exact ⟨U, le_rfl, .refl, by simp⟩
    | insert l F _ ih =>
      obtain ⟨H, le, r, h⟩ := ih
      let φ := l.toAddMonoidHom.toMultiplicative.comp (e.comp (Subgroup.inclusion le))
      refine ⟨φ.ker.map H.subtype, (Subgroup.map_subtype_le _).trans le, ?_, fun ⟨x, _⟩ => ?_⟩
      swap
      · rw [Finset.forall_mem_insert, ← h]
        exact ⟨fun ⟨y, m, (k : y.1 = x)⟩ => by subst k; exact ⟨m, y.2⟩, fun m => ⟨⟨x, m.2⟩, m.1, rfl⟩⟩
      clear_value φ
      rcases eq_or_ne φ 1 with rfl | ne
      · simpa [← MonoidHom.range_eq_map]
      refine .head ⟨Subgroup.map_subtype_le _, _, _, φ.rangeRestrict, inferInstance, ⟨fun _ => ne (MonoidHom.ext fun x => ?_)⟩, Subgroup.inclusion_injective _, ?_,
        φ.rangeRestrict_surjective⟩ r
      · exact (φ.range.subtype.isOfFinOrder (isOfFinOrder_of_finite (φ.rangeRestrict x))).eq_one'
      · rw [Subgroup.inclusion_range, φ.ker_rangeRestrict]
        exact Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
  let b := Module.finBasis ℤ (M ⧸ Submodule.torsion ℤ M)
  obtain ⟨T, le, r, h⟩ := key (Finset.univ.image fun i => b.coord i ∘ₗ Submodule.mkQ _)
  have := Module.finite_of_fg_torsion (Submodule.torsion ℤ M) Submodule.torsion_isTorsion
  refine ⟨T, le, r, .of_injective (β := Submodule.torsion ℤ M) (fun x => ⟨(e ⟨x, le x.2⟩).toAdd, ?_⟩) fun x y k =>
    Subgroup.inclusion_injective le (inj (congrArg Subtype.val k)), fun x m o => (h ⟨x, m⟩).2 fun l _ => ?_⟩
  · exact (Submodule.Quotient.mk_eq_zero _).1 (b.forall_coord_eq_zero_iff.1 fun i => (h ⟨x, le x.2⟩).1 x.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · exact ((l.toAddMonoidHom.toMultiplicative.comp e).isOfFinOrder (x := ⟨x, m⟩) (U.subtype_injective.isOfFinOrder_iff.1 o)).eq_one'

variable (F : Subgroup Γ) (u : Γ →* G)

variable (H) in
def above : Subgroup Γ := F ⊓ H.comap u

variable (H) in
def down : above H F u →* H := (u.comp (Subgroup.subtype _)).codRestrict _ fun γ => γ.2.2

variable {F u} (v : Φ.Valid) (h : ∀ H, (Φ.res (above H F u).subtype).IsCocycle (chS χ H) (down H F u) π g c)

theorem over_mono (le : H ≤ H') : above H F u ≤ above H' F u := fun _ m => ⟨m.1, le m.2⟩

theorem Ext.over {Z : Type} [Group Z] {le : H ≤ H'} {q : H' →* Z} (E : Ext (Subgroup.inclusion le) q) (su : H' ≤ F.map u) :
    Ext (Subgroup.inclusion (over_mono le)) (q.comp (down H' F u)) := by
  refine ⟨Subgroup.inclusion_injective _, ?_, E.surj.comp fun ⟨x, m⟩ => ?_⟩
  · rw [← MonoidHom.comap_ker, ← E.exact, Subgroup.inclusion_range, Subgroup.inclusion_range]
    exact Subgroup.ext fun x => and_iff_right x.2.1
  · obtain ⟨γ, k, rfl⟩ := su m
    exact ⟨⟨γ, k, m⟩, rfl⟩

include v h

theorem quasiIso_cap_chS_of_isCyclic [Fintype T] [IsCyclic T] (su : T ≤ F.map u) (t : (Φ.res (above ⊥ F u).subtype).IsTrace g c ⊤) :
    IsQuasiIsomorphism ((Φ.res (above T F u).subtype).cap (chS χ T) π g c) :=
  have E : Ext (Subgroup.inclusion bot_le) (.id T) := ⟨Subgroup.inclusion_injective _, by simp, surjective_id⟩
  of_finite (h T) (v.res _ Subtype.val_injective) valid_chS (E.over su) E (fun _ => rfl) (quasiIso_cap_chS_bot (h ⊥) (v.res (above ⊥ F u).subtype Subtype.val_injective) t)

theorem tate_steps (P : Per Λ) (r : Relation.ReflTransGen Step T U) (su : U ≤ F.map u) (q : IsQuasiIsomorphism (P.map ((Φ.res (above T F u).subtype).cap (chS χ T) π g c))) :
    IsQuasiIsomorphism (P.map ((Φ.res (above U F u).subtype).cap (chS χ U) π g c)) := by
  induction r with
  | refl => exact q
  | tail _ s ih =>
    obtain ⟨le, Z, _, q, _, _, E⟩ := s
    exact of_infinite (h _) (v.res _ Subtype.val_injective) valid_chS (E.over su) E (fun _ => rfl) P (ih (le.trans su))

end ArtinAllFields.Zeta.Tate
