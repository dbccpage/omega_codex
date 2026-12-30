import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamEnds.CosetClasses
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Shapiro
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamFibreDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.Edge
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre
open ArtinSoluble.Z.K (cob_map map_cob)
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {χ : (Af K)ˣ →* Rˣ} {a : GA K n × GA K 1} {κ : X.KroneckerData R} {T : Set (Fin (n + 1))} {H : Hyp n R X S} {f : GA K n → H.W} {b : Bool}

theorem desc_eq {Γ I A M : Type} [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M] {Φ : Sys R Γ I A} {η} (L : Φ.Ch →ₗ[R] M)
    (h : ∀ s, ∀ a ∈ Φ.sub s, L (Φ.of s a) = (η : List I → A → M) s a) : Φ.desc η = L := by
  have x : ∃ L : Φ.Ch →ₗ[R] M, ∀ s, ∀ a ∈ Φ.sub s, L (Φ.of s a) = η s a := ⟨L, h⟩
  rw [Sys.desc, dif_pos x]
  exact Sys.hom_ext fun s _ a m => by rw [x.choose_spec s a m, h s a m]

theorem isAmalgamSimplex_univ {s} (o : AmalgamFibre.Ok X S a T s) : AmalgamFibre.Ok X S a .univ s := fun x m => ⟨trivial, (o x m).2⟩

theorem isMap_cover : (cover X S χ a T).IsMap (cover X S χ a .univ) id id id := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun s _ φ m => ?_, fun _ _ _ _ m => by rwa [List.map_id]⟩
  obtain rfl | ⟨o, k⟩ := sub_cases m
  exacts [zero_mem _, by simpa [isAmalgamSimplex_univ o]]

theorem isMap_mir_univ : (H.mir χ a T).IsMap (H.mir χ a .univ) id id id := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun s _ φ m => ?_, fun _ _ _ _ m => by rwa [List.map_id]⟩
  rw [Hyp.mir_sub] at m
  split_ifs at m with o
  · rwa [List.map_id, Hyp.mir_sub, if_pos (isAmalgamSimplex_univ o)]
  · exact bot_le (a := Sys.sub _ _) m

theorem isMap_pair (hf : f ∈ H.atLat a) : (cover X S χ a T).IsMap (H.mir χ a T) Subtype.val id fun φ z => φ z.2 • f z.1 := by
  refine ⟨fun _ _ => rfl, fun _ _ => .of_comb fun _ _ _ _ _ => ?_, fun g _ _ _ _ => ?_, fun s _ φ m => ?_,
    fun _ _ _ _ m z k => smul_eq_zero_of_left (m _ (by simpa using k.2)) _⟩
  · ext; simp [add_smul, mul_smul]
  · ext; simp [mul_smul, show g.1.1.m.1 = 1 from g.2]
  obtain rfl | ⟨o, k⟩ := sub_cases m
  · simp only [Pi.zero_apply, zero_smul]; exact Submodule.zero_mem _
  · rw [List.map_id, Hyp.mir_sub, if_pos o]; exact Submodule.subset_span ⟨f, hf, φ, k, rfl⟩

theorem allowed_end (pos : n ≠ 0) {s t} (o : AmalgamFibre.Ok X S a {endPos n b} s) (le : t ⊆ s) : Allowed t :=
  have : Allowed s := by cases b; exacts [(exists_flat pos o).choose_spec.allowed, allowed_true pos o]
  fun u a v b => this u (List.map_subset _ le a) v (List.map_subset _ le b)

theorem valCap_pair {s φ} (o : Allowed s) (m : φ ∈ schwartzOnComponents n R S) :
    H.valCap χ a κ s (fun z => φ z.2 • f z.1) = (val S a κ s φ : R) • fun m => point X S χ a m.2 • f m.1 := by
  ext x
  have := integ_map ((κ.cocycle _).dist _ o) (isSch_at (a := a) (y := 0) m) (LinearMap.toSpanSingleton R _ (f x.1))
  rw [Pi.smul_apply, smul_comm, val_eq_valAt]
  simp only [LinearMap.toSpanSingleton_apply] at this
  rw [valAt, ← this]
  simp only [Hyp.valCap, val, stdTest_eq, ite_smul, one_smul, zero_smul, sub_zero]

theorem plain_mul (γ g : GeneralLinearOver K 1) : (.plain (γ * g) : SubspaceFlagVertex K 1) = γ • .plain g := Vx.ext rfl (Set.image_empty _).symm

def bare (s : List (SubspaceFlagVertex K n × SubspaceFlagVertex K 1)) : List (SubspaceFlagVertex K n × GeneralLinearOver K 1) := s.map fun j => (j.1, j.2.g)

variable (lev : IsLev p S)
include lev

theorem valid_cover : (cover X S χ a T).Valid := (valid_uni χ a _ lev).res _ Subtype.val_injective

theorem deck_of (g s φ) : Sys.deck _ _ g ((cover X S χ a T).of s φ) = (cover X S χ a T).of (s.map ((uni X S χ a T).act g)) ((uni X S χ a T).ρ g φ) :=
  (valid_uni χ a T lev).deck_of _ (by rw [Subgroup.range_subtype]; exact MonoidHom.normal_ker _) g s φ

section
variable {e} (he : IsSec S 1 a T κ e)
include he

omit lev in
theorem sec_eqv (g : grp X S a) (s) : e (bare (List.map (Prod.map (g.1.m.1 • ·) (g.1.m.2 • ·)) s)) = Sys.deck _ _ g (e (bare s)) := by
  rw [← he.eqv, MonoidHom.one_apply, Units.val_one, one_smul, bare, bare, List.map_map, List.map_map]
  rfl

theorem isCycles : IsCycles (R := R) X S 1 a (leviGrp X S a) (deg K * n : ℕ) fun s => inc _ _ (e (bare s)) := by
  have i := isMap_cover (X := X) (S := S) (χ := (1 : _ →* Rˣ)) (a := a) (T := T)
  have k := i.isHom (valid_cover lev) (valid_cover lev)
  refine ⟨fun _ => id, by simp only [bare, List.map_nil, he.nil, map_zero], fun s => ?_, fun s => ?_, fun g _ s => ?_, fun s => ?_⟩
  · simpa only [bare, List.length_map, add_zero] using k.deg (he.degree (bare s))
  · refine (Submodule.span_le (p := (Sys.chainsOnVertices _ _).comap (inc _ _))).2 ?_ (he.mem (bare s))
    rintro _ ⟨t, φ, v, rfl⟩
    by_cases m : φ ∈ (cover (R := R) X S 1 a T).sub t
    · exact Submodule.subset_span ⟨_, _, by rw [List.map_id]; rwa [bare, List.map_map] at v, (i.map_of m).symm⟩
    · rw [Sys.of_eq_zero (.inr (.inl m))]; exact Submodule.zero_mem _
  · rw [sec_eqv he]
    induction e (bare s) using Sys.Ch.ind with
    | add _ _ a b => simp only [map_add, a, b]
    | of t φ m => rw [i.map_of m, deck_of lev, deck_of lev, i.map_of ((valid_uni 1 a T lev).sub_act g t φ m), List.map_id, List.map_id]; rfl
  · rw [k.comm, he.closed, map_cob]; exact cob_map _ _ _

theorem isCo_sweep : (H.base a (leviGrp X S a)).IsCo fun s f => Sys.map _ (H.mir 1 a T) id (fun φ z => φ z.2 • f z.1) (e (bare s)) := by
  refine ⟨fun _ => by simp only [bare, List.map_nil, he.nil, map_zero], fun s => .of_comb fun r f hf g hg => ?_, fun s f hf z => ?_, fun g s f hf hg => ?_⟩
  · induction e (bare s) using Sys.Ch.ind' with
    | zero => simp only [map_zero, smul_zero, add_zero]
    | add _ _ a b => simp only [map_add, a, b, smul_add]; abel
    | of t ne φ m =>
      rw [(isMap_pair hf).map_of m, (isMap_pair hg).map_of m, (isMap_pair (add_mem (Submodule.smul_mem _ r hf) hg)).map_of m,
        ← ((Sys.isCo_of _).lin _).comb r ((isMap_pair hf).sub t ne φ m) ((isMap_pair hg).sub t ne φ m)]
      exact congrArg _ (funext fun z => by simp [smul_comm r])
  · refine (Submodule.span_le (p := LinearMap.ker _)).2 ?_ (he.mem (bare s))
    rintro _ ⟨t, φ, v, rfl⟩
    by_cases m : φ ∈ (cover (R := R) X S 1 a T).sub t
    · refine ((isMap_pair hf).map_of m).trans (Sys.of_null fun x k => smul_eq_zero_of_right _ (z _ fun F sh => k.1 F ?_))
      rw [bare, List.map_map] at v
      simp only [Shares, List.forall_mem_map] at sh ⊢
      intro i m
      obtain ⟨j, m, q⟩ := List.mem_map.1 (v i m)
      exact q.le (sh j m)
    · rw [Sys.of_eq_zero (.inr (.inl m))]; exact Submodule.zero_mem _
  · refine (congrArg _ (sec_eqv he g.1 s)).trans ?_
    induction e (bare s) using Sys.Ch.ind with
    | add _ _ a b => simp only [map_add, a, b]
    | of t φ m =>
      rw [deck_of lev, (isMap_pair hf).map_of m, (isMap_pair hg).map_of ((valid_uni 1 a T lev).sub_act g t φ m), List.map_id, List.map_id,
        ← Sys.Shapiro.of_act (H.mir_valid_of_isLev 1 a T lev) g t]
      exact congrArg _ (funext fun z => mul_smul _ _ _)

theorem isHom_sweep : IsHom (deg K * n : ℕ) (H.sweep 1 a T (leviGrp X S a) fun s => e (bare s)) := by
  have k {f} (hf : f ∈ H.atLat a) := (isMap_pair hf).isHom (valid_cover lev) (H.mir_valid_of_isLev 1 a T lev)
  refine (isCo_sweep lev he).isHom (H.base_valid a _ le_rfl) (fun s f hf => ?_) fun s _ f hf => ?_
  · simpa only [bare, List.length_map, add_zero] using (k hf).deg (he.degree (bare s))
  · rw [(k hf).comm, he.closed, map_cob]; exact cob_map _ _ _

theorem inc_sweep : (H.sweep 1 a .univ (leviGrp X S a) fun s => inc _ _ (e (bare s))) = inc _ _ ∘ₗ H.sweep 1 a T _ fun s => e (bare s) :=
  desc_eq _ fun s f hf => by
    simp only [LinearMap.comp_apply, Hyp.sweep, (isCo_sweep lev he).desc_of hf]
    induction e (bare s) using Sys.Ch.ind' with
    | zero => simp only [map_zero]
    | add _ _ a b => simp only [map_add, a, b]
    | of t ne φ m =>
      rw [(isMap_pair hf).map_of m, isMap_cover.map_of m, isMap_mir_univ.map_of ((isMap_pair hf).sub t ne φ m), (isMap_pair hf).map_of (isMap_cover.sub t ne φ m)]
      rfl

end

variable {e} (he : IsSec S 1 a {endPos n b} κ e)
include he

theorem val_sec (pos : n ≠ 0) {a₁} (le : SubLat S a₁ a.1) (j) : (cover (R := R) X S 1 a .univ).desc (val S (a₁, a.2) κ) (inc _ _ (e [j])) =
    if b then 1 else (eps p .univ R (X.cls (part Sᶜ (a₁ / a.1)))⁻¹ : R) := by
  have pull {Γ Γ' : Type} {Φ : Sys R Γ (AmalgamVertex n K) ((Fin n → Af K) → R)} {Ψ : Sys R Γ' _ _} {q} {η : _ → _ → R} (i : Φ.IsMap Ψ q id id) (c : Ψ.IsCo η) (x) :
      Ψ.desc η (inc Φ Ψ x) = Φ.desc η x := by
    rw [desc_eq (η := η) (Ψ.desc η ∘ₗ inc Φ Ψ) fun s φ m => ?_]; rfl
    obtain rfl | ne := eq_or_ne s []
    · simp [c.nil]
    rw [LinearMap.comp_apply, i.map_of m, c.desc_of (i.sub s ne φ m), List.map_id]; rfl
  have one : Sys.desc _ (val S a κ) (e [j]) = (1 : R) := by
    refine .trans ?_ (he.sec R (fun t => if t.length = 1 then 1 else 0) (by simp) (by simp) [j])
    congr 2
    ext s φ
    by_cases l : s.length = deg K * n + 1
    · simp [cup, l]
    · simp [cup, val, integ, (κ.cocycle _).deg (s.map AmalgamVertex.kron) (by simpa [mul_comm n] using l), show s.length - deg K * n ≠ 1 by omega]
  have i : (translationCovering (R := R) X S 1 a b).IsMap (cover X S 1 a {endPos n b}) (fun g => ⟨g, congr($(g.2).1)⟩) id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun s _ φ m => by rwa [List.map_id], fun _ _ _ _ m => by rwa [List.map_id]⟩
  obtain ⟨z, cl, q⟩ := he.trans j
  rw [← q, pull i (val_cocycle a _ κ lev subLat_self).1] at one
  rw [pull isMap_cover (val_cocycle a _ κ lev le).1, ← q, pull i (val_cocycle a _ κ lev le).1, val_end κ lev pos le b cl, one, mul_one]

theorem cap_sweep (h : H.Ok 1) : Htpy R 0
    (Sys.cap _ (X.leviSys S H.π 1 H.𝓘) AmalgamVertex.levi (deg K * n) (H.valCap 1 a κ) ∘ₗ H.sweep 1 a _ (leviGrp X S a) fun s => e (bare s)) (H.toProd a _) := by
  have v := h.kunneth.1
  have i := H.base_isMap_levi a (leviGrp X S a)
  have me {f} (hf : f ∈ H.atLat a) (t) : (fun m => point (R := R) X S 1 a m.2 • f m.1) ∈ (X.leviSys S H.π 1 H.𝓘).sub t :=
    Submodule.mem_sup_left ((H.base_isMap_tidy a ⊥).sub [default] (by simp) f hf)
  have nu {s t f} (z : f ∈ (H.base a (leviGrp X S a)).null s) (le : t.map Prod.fst ⊆ s.map Prod.fst) :
      (fun m => point (R := R) X S 1 a m.2 • f m.1) ∈ (X.leviSys S H.π 1 H.𝓘).null t :=
    fun x k => smul_eq_zero_of_right _ (z _ fun F sh => k F fun _ m => sh _ (le m))
  have j : (H.base a (leviGrp X S a)).IsMap (X.leviSys S H.π 1 H.𝓘) (·.1.1.m) (fun j => (j.1, .plain j.2.g)) fun f m => point (R := R) X S 1 a m.2 • f m.1 :=
    ⟨fun _ _ => Prod.ext rfl (plain_mul _ _), i.lin, i.eqv, fun _ _ _ m => me m _, fun _ _ _ _ z => nu z (by simp [Function.comp_def])⟩
  refine .trans (.of_eq (LinearMap.congr_fun (Sys.hom_ext fun s _ f hf => ?_)))
    (j.prism i (H.base_valid a _ le_rfl) v fun _ _ _ m => ⟨me m _, fun z => nu z (by simp [Function.comp_def])⟩)
  have := he.sec _ (fun t => (X.leviSys S H.π 1 H.𝓘).of (t.map fun j => (j.1, .plain j.2)) fun m => point (R := R) X S 1 a m.2 • f m.1) Sys.of_nil
    (fun u m t => ?_) (bare s)
  · rw [desc_eq (Sys.cap _ (X.leviSys S H.π 1 H.𝓘) AmalgamVertex.levi (deg K * n) (H.valCap 1 a κ) ∘ₗ
      (cover (R := R) X S 1 a {endPos n b}).map (H.mir 1 a {endPos n b}) id fun φ z => φ z.2 • f z.1)] at this
    · rw [j.map_of hf, LinearMap.comp_apply, Hyp.sweep, (isCo_sweep lev he).desc_of hf]
      exact this.trans (by rw [bare, List.map_map]; rfl)
    intro t φ m
    obtain rfl | ne := eq_or_ne t []
    · simp [cup]
    obtain rfl | ⟨o, k⟩ := sub_cases m
    · simp [cup, val_eq_valAt, valAt_zero κ lev]
    rw [LinearMap.comp_apply, (isMap_pair hf).map_of m, (Hyp.isCocycle_valCap 1 a _ κ h).cap_of (H.mir_valid_of_isLev 1 a _ lev) v ((isMap_pair hf).sub t ne φ m),
      List.map_id, valCap_pair (allowed_end h.pos o (List.drop_subset _ _)) k, ((Sys.isCo_of _).lin _).smul _ _ (me hf _), cup, List.map_map]
    rfl
  · have k : Fixes X S a.2 u := by
      rwa [Fixes, mul_assoc, show X.emb u * a.2 = a.2 * X.emb u from ?_, inv_mul_cancel_left]
      ext i j : 2
      simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    refine .trans (congrArg₂ _ ?_ ?_) (Sys.Shapiro.of_act v (1, u) _ _)
    · simp [Side.leviSys, plain_mul]
    · simp [Side.leviSys, Lat.point_one, Lat.fixes_iff k]

end ArtinAllFields.Zeta.Edge
