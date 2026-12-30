import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.MatrixRepresentation
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TwistedMatrixFreeness.Fam
open ArtinSoluble ArtinSoluble.CA Function Gal RankInduction₂ IsLocalRing Filter Polynomial
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {J Λ κ ι : Type} [Fintype J] {n : ℕ} [CommRing Λ] [IsCNL Λ] [Field κ] [Algebra Λ κ]
  [Fintype ι] [DecidableEq ι] {d : Exp J n} {H : Subgroup (𝔾 p)} {S : D.K.Lev} {P : Pl D J n Λ} {I : Set (Fin (n + 1))}

local notation "Q" => Pl.map (algebraMap Λ κ) P

theorem eps_Γ {R : Type} [CommRing R] [Algebra Λ R] (g) (m : g ∈ D.Γ.subgroupOf (H ⊓ D.E.E)) : epsChar _ Λ R g = 1 := epsChar_eq_one (D.mem_Γ.1 m).2

variable (h : Fam d H S P)
include h

theorem Γ_le : D.Γ ≤ H ⊓ D.E.E := D.Γ_le_K.trans h.K_le
theorem normal : (D.Γ.subgroupOf (H ⊓ D.E.E)).Normal := ⟨fun x m g => D.galois_Γ.conj_mem g (h.le_F g.2) x m⟩
theorem spans (sp : Submodule.span κ (Set.range fun g : D.Γ => (Q).r g) = ⊤) :
    Submodule.span κ (Set.range ((h.rp κ).r.comp (D.Γ.subgroupOf _).subtype)) = ⊤ := by
  rw [eq_top_iff, ← (h.rp κ).T.co.symm.range, ← Submodule.map_top, ← sp, Submodule.map_span_le]
  rintro _ ⟨g, rfl⟩
  exact Submodule.subset_span ⟨⟨⟨g, h.Γ_le g.2⟩, g.2⟩, rfl⟩

theorem exists_z (char : H = D.K.G → (p : κ) ≠ 0) (U : Set (ScaledMatrixAlgebra h.ok (Q).t (Q).l)) (one : 1 ∈ U)
    (hz : H = D.K.G → ∃ z : ↥(H ⊓ D.E.E), eps p z ≠ 1 ∧ ∀ N, (h.rp κ).r z ^ N ∈ U) :
    ∃ z, (epsChar _ Λ κ z : κ) ≠ 1 ∧ (∀ g, g * z * g⁻¹ * z⁻¹ ∈ D.Γ.subgroupOf (H ⊓ D.E.E)) ∧ (h.rp κ).r z ∈ U := by
  obtain ⟨f⟩ := padicHom_nonempty h.pm
  simp only [epsChar_eq h.pm f]
  rcases h.grp with e | e
  · obtain ⟨z, ne, m⟩ := hz e
    refine ⟨z ^ D.L₀.toSubgroup.relIndex D.F, fun c => ?_, fun g => D.central (pow_mem_L₀ (h.le_F z.2)) (h.le_F g.2), by rw [map_pow]; exact m _⟩
    have inj : Injective ((algebraMap Λ κ).comp f) := (injective_iff_map_eq_zero _).2 fun x c => by_contra fun n => by
      rw [PadicInt.unitCoeff_spec n, map_mul, map_pow, map_natCast] at c
      exact mul_ne_zero ((Units.isUnit _).map _).ne_zero (pow_ne_zero _ (char e)) c
    have c := (map_eq_one_iff _ inj).1 c
    rw [Subgroup.coe_pow, map_pow, Units.val_pow_eq_pow_val, ← sub_eq_zero, ← geom_sum_mul] at c
    have c := congrArg PadicInt.toZMod ((mul_eq_zero.1 c).resolve_right fun c => ne (Units.ext (sub_eq_zero.1 c)))
    obtain ⟨t, ht⟩ := (dvd_pow_self _ D.a_pos.ne').trans (D.K_mu z (e.le z.2.1))
    exact D.coprime (by simpa [eq_add_of_sub_eq ht, ZMod.natCast_eq_zero_iff] using c)
  obtain ⟨z, a, b, c⟩ := h.exists_neg e
  refine ⟨z, fun c => ?_, fun g => D.central a (h.le_F g.2), by rwa [← h.φ_r, show (h.rp Λ).r z = 1 from c, map_one]⟩
  refine ((h.isUnit (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 D.K.odd)).map (algebraMap Λ κ)).ne_zero ?_
  simp only [b, Units.val_neg, Units.val_one, map_neg, map_one] at c
  rw [map_natCast]; push_cast; linear_combination -c

variable (lev : D.IsLevel A.set S)
include lev

theorem far_of {F : Frame _ ι} {𝔫} (f : F.Fit (h.rp κ).T 𝔫) (det : Det Λ ((h.rp κ).rep f) S.set A.set) :
    ∀ᶠ T in far A, (Q).Free d H Λ T {m | (h.rp κ).T.co.symm m ∈ 𝔫} := by
  refine eventually_map.2 ?_
  filter_upwards [Det.far (K := h.fld) ⟨S, lev⟩ ((h.rp κ).isRep f) h.complex (h.isLevel lev) det, eventually_ge_atTop (⟨S, lev⟩ : A.Level)] with T a l
  have r : IsPlainRepresentation Λ d H T.1 Q := { h.rp κ with unr := fun g i => (h.rp κ).unr g (inertiaOff_anti l i) }
  exact (r.free_iff f).2 a

omit lev in
theorem kills {F : Frame _ ι} {𝔫} (f : F.Fit (h.rp κ).T 𝔫) {y} (t : y ∈ trivialOn ((h.rp κ).rep f).lin A.set) {w} (a : w ∈ A.set) {g : ↥(H ⊓ D.E.E)}
    (e : g • w = w) {m} (o : m ∈ 𝔫) (c : m * (h.rp κ).r g = (h.rp κ).r g * m) : F.ev (h.rp κ).T (y g) m = 0 := by
  obtain ⟨x, hx⟩ := t w a
  rw [hx g e, map_sub, LinearMap.sub_apply, ((h.rp κ).model f).act g x m o, c, can₄, eps_Γ g (A.split w a e)]; simp

theorem far_whole (char : H = D.K.G → (p : κ) ≠ 0) (sp : Submodule.span κ (Set.range fun g : D.Γ => (Q).r g) = ⊤) :
    ∀ᶠ T in far A, (Q).Free d H Λ T .univ := by
  obtain ⟨z, ne, cen, -⟩ := h.exists_z char .univ trivial fun _ => by
    obtain ⟨x, -, e⟩ := D.exists_witness (D.V_subset ((D.place_mem_V (g := 1)).2 (map_one _)))
    exact ⟨⟨x, h.K_le x.2⟩, fun (c : eps p x = 1) => by simp [c, (Fact.out : p.Prime).ne_zero] at e, fun _ => trivial⟩
  refine h.far_of lev Frame.whole_fit_top fun y c t => ((h.rp κ).model _).whole h.normal eps_Γ ne cen c.mul (h.spans sp) ?_
  refine dense A h.Γ_le (C := {g | (Frame.whole _).ev (h.rp κ).T (y g) ((h.rp κ).r g) = 0}) (IsCont.isClosed_zero (A := Λ) ?_)
    fun w a g e _ => h.kills _ t a e trivial rfl
  simp only [Frame.ev_apply]
  exact .sum _ fun j _ => (c.cont.apply j).mul ((h.rp κ).cont _ _)

omit lev in
theorem exists_killed (k : IsPlainRepresentation Λ d H S Q) (o : I) (s : k.T.Split I) {y} (c : IsCont Λ y) (t : y ∈ trivialOn (k.rep (Frame.part_fit_acr_of_split o s)).lin A.set)
    (g) (mg : g ∈ D.Γ.subgroupOf (H ⊓ D.E.E)) : ∃ m ∈ k.T.idempotentOffBlockSubmodule I, m ≠ 0 ∧ m * k.r g = k.r g * m ∧ (Frame.part o).ev k.T (y g) m = 0 := by
  let ad (g) := LinearMap.mulLeft κ (k.r g⁻¹) ∘ₗ .mulRight κ (k.r g) - .id
  have cm {g m} (e : ad g m = 0) : m * k.r g = k.r g * m := (can₃ k.r g _).symm.trans (congrArg _ (sub_eq_zero.1 e))
  let f (g) : k.T.idempotentOffBlockSubmodule I →ₗ[κ] Option (Fin (n + 1) × Fin (n + 1)) → κ :=
    .pi fun j => j.elim ((Frame.part o).ev k.T (y g)) (fun q => (Frame.whole _).co k.T q ∘ₗ ad g) ∘ₗ Submodule.subtype _
  have cl := isClosed_ker (Λ := Λ) f fun m => Option.forall.2
    ⟨c.map ((((Frame.part o).ev k.T).flip m.1).restrictScalars Λ), fun q => (k.cont_ad m.1 q.1 q.2).sub (.const (k.T.co m.1 q.1 q.2))⟩
  obtain ⟨m, e, ne⟩ := dense A h.Γ_le cl (fun w a g e _ => by
    have : ¬ Injective ((ad g).restrict (p := k.T.idempotentOffBlockSubmodule I) (q := k.T.idempotentOffBlockSubmodule I) fun m x => Submodule.mem_sup_right (s.conj x (can₂ _ g))) := fun i => by
      obtain ⟨m, e⟩ := LinearMap.surjective_of_injective i ⟨_, TwistedMatrixAlgebra.e_mem⟩
      exact zero_ne_one (((s.conj m.2 (can₂ k.r g) o o .rfl).symm.trans (congrArg (k.T.co ·.1 o o) e)).trans (TwistedMatrixAlgebra.co_e o.2))
    rw [injective_iff_map_eq_zero] at this; push Not at this
    obtain ⟨m, z, ne⟩ := this
    have z : ad g m = 0 := congrArg Subtype.val z
    exact ⟨m, _root_.funext (Option.forall.2 ⟨h.kills _ t a e m.2 (cm z), fun q => congrArg (k.T.co · q.1 q.2) z⟩), ne⟩) g mg
  exact ⟨m, m.2, fun c => ne (Subtype.ext c), cm (k.T.ext fun i j => congrFun e (some (i, j))), congrFun e none⟩

theorem far_part (char : H = D.K.G → (p : κ) ≠ 0) (sp : Submodule.span κ (Set.range fun g : D.Γ => (Q).r g) = ⊤) (o : I) (s : (Q).Splits d I)
    (nil : (h.rp κ).T.Nil) (sq : H = D.K.G → ∀ i m k, i ≠ m → m ≠ k → (h.rp κ).T.c i m k = 0)
    (ind : ∃ g ∈ D.Γ, Injective fun a : Fin (n + 1) → ℕ => ∏ i, (Q).r g i i ^ a i) (hz : H = D.K.G → ∃ z ∈ D.K.G, eps p z ≠ 1 ∧ ∀ i, (Q).r z i i = 1) :
    ∀ᶠ T in far A, (Q).Free d H Λ T (across I) := by
  have k := h.rp κ
  obtain ⟨z, ne, cen, sq⟩ := h.exists_z char {a | ∀ m, (a - 1) * m * (a - 1) = 0} (by simp) fun e => by
    obtain ⟨z, m, ne, one⟩ := hz e
    refine ⟨⟨z, h.K_le m⟩, ne, fun N x => k.T.ext fun i j => (k.T.mul ..).trans (Finset.sum_eq_zero fun a _ => ?_)⟩
    have dg (i) : k.T.co (k.r ⟨z, h.K_le m⟩ ^ N - 1) i i = 0 := by
      rw [map_sub, Matrix.sub_apply, sub_eq_zero]
      induction N with
      | zero => rw [pow_zero]
      | succ N ih => rw [pow_succ, nil.diag, ih]; exact (congrArg _ (one i)).trans (mul_one _)
    rcases eq_or_ne i a with rfl | x
    · rw [nil.diag, dg]; ring
    rcases eq_or_ne a j with rfl | y
    · rw [dg, mul_zero]
    · rw [sq e i a j x y]; ring
  obtain ⟨g₀, m₀, ind⟩ := ind
  have s := k.split s
  rw [k.across_eq]
  have gen := nil.exists_gen s (k.r.comp (D.Γ.subgroupOf _).subtype) (h.spans sp) (g₀ := ⟨⟨g₀, h.Γ_le m₀⟩, m₀⟩) ind
  exact h.far_of lev (Frame.part_fit_acr_of_split o s) fun y c t => (k.model (Frame.part_fit_acr_of_split o s)).part (y := y) (g₀ := ⟨⟨g₀, h.Γ_le m₀⟩, m₀⟩) (Γ := D.Γ.subgroupOf _)
    h.normal eps_Γ ne cen c.mul sq gen (h.exists_killed k o s c.cont t)

theorem open_of {F : Frame _ ι} {𝔫 𝔫'} (f : F.Fit (h.rp Λ).T 𝔫) (f' : F.Fit (h.rp κ).T 𝔫') (fr : (Q).Free d H Λ S {m | (h.rp κ).T.co.symm m ∈ 𝔫'})
    (lift : ∀ v : D.K.Prime, v.place ∈ A.set → ∀ x, ((h.rp κ).rep f').lin (Subgroup.inclusion h.K_le (frob v)) x = x →
      x ∈ Submodule.span κ ((algebraMap Λ κ ∘ ·) '' localInv ((h.rp Λ).rep f).lin v.place)) :
    ∃ u, algebraMap Λ κ u ≠ 0 ∧ ∀ (k : Type) [Field k] [Algebra Λ k], algebraMap Λ k u ≠ 0 → ∀ {𝔫}, F.Fit (h.rp k).T 𝔫 →
      (P.map (algebraMap Λ k)).Free d H Λ S {m | (h.rp k).T.co.symm m ∈ 𝔫} := by
  rw [IsPlainRepresentation.free_iff _ f'] at fr
  rw [← h.base_rep f f'] at fr lift
  obtain ⟨u, ne, hu⟩ := Det.isOpen (K := h.fld) (Z := S.set \ pPlaces p) ((h.rp Λ).isRep f) h.complex (h.isLevel lev)
    (fun v : {v : S.primes // ¬ Wild v.1} => v.1.1.place) (fun v => ⟨S.mem_primes.1 v.1.2, v.2⟩) (fun w m => by
      obtain ⟨v, g, mg, rfl⟩ := (Gal.isReps S).surj w m.1
      exact ⟨⟨v, fun c => m.2 ((isLevel_pPlaces D.K.K).1.1 g mg _ c)⟩, ⟨g, h.K_le mg⟩, rfl⟩)
    (fun v x m => lift v.1.1 ((lev.mem _ (S.mem_primes.1 v.1.2)).resolve_left v.2) x (m _ (frob_mem _))) fr
  exact ⟨u, ne, fun k _ _ ne _ g => by rw [IsPlainRepresentation.free_iff _ g, ← h.base_rep f g]; exact hu k ne⟩

variable (sep : ∀ v : D.K.Prime, v.place ∈ A.set → ((P.map (algebraMap Λ κ)).charpoly d (frob v)).Separable)
include sep

theorem open_whole (fr : (Q).Free d H Λ S .univ) :
    ∃ u, algebraMap Λ κ u ≠ 0 ∧ ∀ (k : Type) [Field k] [Algebra Λ k], algebraMap Λ k u ≠ 0 → (P.map (algebraMap Λ k)).Free d H Λ S .univ := by
  refine (h.open_of lev Frame.whole_fit_top Frame.whole_fit_top fr fun v a x e => ?_).imp fun u m => ⟨m.1, fun k _ _ n => m.2 k n Frame.whole_fit_top⟩
  have k := h.rp κ; have l := h.rp Λ
  let F := Frame.whole (Fin (n + 1))
  have tame : ¬ Wild v := (A.moving _ a).not_mem_pPlaces
  set g := Subgroup.inclusion h.K_le (frob v)
  let τ := Subgroup.inclusion h.K_le (tau v)
  rw [(k.model _).fixed_iff (eps_Γ g (A.split _ a (frob_mem v)))] at e
  obtain ⟨Ψ, tr, f, hΨ⟩ := exists_divided (l.r g) (P.charpoly d (frob v))
  simp only [show aeval (l.r g) (P.charpoly d (frob v)) = 0 from cayley h.ok P.t P.l _, zero_mul, mul_zero, sub_self, add_zero] at tr
  obtain ⟨b, inv, cm⟩ : ∃ b, b * h.φ κ (aeval (l.r g) (P.charpoly d (frob v)).derivative) = 1 ∧ b * k.r g = k.r g * b := by
    obtain ⟨U, V, c⟩ := sep v a
    have c := congrArg (aeval (k.r g)) c
    rw [map_add, map_mul, map_mul, map_one, show aeval (k.r g) ((Q).charpoly d (frob v)) = 0 from cayley h.ok _ _ _, mul_zero, zero_add,
      ← show (P.charpoly d (frob v)).map (algebraMap Λ κ) = (Q).charpoly d (frob v) from map_charpoly .., derivative_map] at c
    exact ⟨aeval (k.r g) V, .trans (congrArg _ (orderMap_aeval ..)) c, by simpa only [aeval_X] using ((Commute.all V X).map (aeval (k.r g))).eq⟩
  let z := F.ev k.T x ∘ₗ .mulLeft κ b
  have : x = ∑ j, z (F.el k.T j) • algebraMap Λ κ ∘ fun i => (F.co l.T j ∘ₗ Ψ) (F.el l.T i) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, comp_apply, smul_eq_mul, LinearMap.comp_apply, h.φ_co]
    rw [← F.ev_apply, Frame.whole_fit_top.ev_eq z _ trivial, hΨ]
    simp only [z, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_add, map_sub, map_mul, h.φ_r, h.map_basisElement, ← mul_assoc]
    rw [inv, cm, mul_assoc (k.r g), e, sub_self, add_zero, one_mul, F.eval_basisElement]
  rw [this]
  refine sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ fun t mt => sub_eq_zero.1 ?_))
  have mg : l.r g ∈ tracial (F.co l.T j ∘ₗ Ψ) := fun m => congrArg (F.co l.T j) (tr m)
  generalize F.co l.T j ∘ₗ Ψ = s at mg
  have fix (t : ↥(H ⊓ D.E.E)) (m : t.1 ∈ v.place.D) (c : l.r t ∈ tracial s) : cobd (l.rep Frame.whole_fit_top).lin (fun i => s (F.el l.T i)) t = 0 :=
    sub_eq_zero.2 (((l.model _).fixed_iff (eps_Γ t (A.split _ a m))).2 fun m => by
      rw [Frame.whole_fit_top.ev_eq s _ trivial, Frame.whole_fit_top.ev_eq s _ trivial]; exact c m)
  have c := ((l.isRep Frame.whole_fit_top).res h.K_le).cobd (M := Λ) fun i => s (F.el l.T i)
  refine IsContCocycle.eq_on_D (K := D.K.K) c (((l.rep Frame.whole_fit_top).res h.K_le).cocycles Λ S.set).zero_mem
    (Deep.marked (v := v) (A.isDeep a _)).1 (fix τ (tau_mem tame) ?_) (fix g (frob_mem v) mg) (g := ⟨t, D.Γ_le_K (A.split _ a mt)⟩) mt
  have ch := congrArg (ScaledMatrixAlgebra.of h.ok P.t P.l) (h.sol.chart ⟨v, tame⟩)
  simp only [map_add, map_sum, map_smul, ScaledMatrixAlgebra.of_iterate, map_sub, ScaledMatrixAlgebra.of_one] at ch
  rw [show l.r τ = 1 + ∑ i, P.η ⟨v, tame⟩ i • (l.r g - 1) ^ i.1 from ch]
  exact add_mem (one_mem _) (sum_mem fun i _ => Subalgebra.smul_mem _ (pow_mem (sub_mem mg (one_mem _)) _) _)

theorem open_part (o : I) (s₀ : (h.rp Λ).T.Split I) (nil : (h.rp κ).T.Nil) (s : (Q).Splits d I) (fr : (Q).Free d H Λ S (across I)) :
    ∃ u, algebraMap Λ κ u ≠ 0 ∧ ∀ (k : Type) [Field k] [Algebra Λ k], algebraMap Λ k u ≠ 0 → (P.map (algebraMap Λ k)).Splits d I →
      (P.map (algebraMap Λ k)).Free d H Λ S (across I) := by
  have k := h.rp κ; have l := h.rp Λ
  have s := k.split s
  rw [k.across_eq] at fr
  refine (h.open_of lev (Frame.part_fit_acr_of_split o s₀) (Frame.part_fit_acr_of_split o s) fr fun v a x e => ?_).imp fun u m =>
    ⟨m.1, fun k _ _ n s => by rw [(h.rp k).across_eq]; exact m.2 k n (Frame.part_fit_acr_of_split o ((h.rp k).split s))⟩
  set g := Subgroup.inclusion h.K_le (frob v)
  have z (q) : x (some q) = 0 := by
    let ad : Module.End κ (k.T.off I) := (LinearMap.mulLeft κ (k.r g⁻¹) ∘ₗ .mulRight κ (k.r g) - .id).restrict
      fun m x => s.conj (Submodule.mem_sup_right x) (can₂ _ g)
    obtain ⟨m, hm⟩ := LinearMap.surjective_of_injective (f := ad) ((injective_iff_map_eq_zero _).2 fun m e => Subtype.ext
      (nil.eq_zero (a := k.r g) s (inj_of_sep h.ok nil (sep v a)) m.2 ((can₃ k.r g _).symm.trans (congrArg _ (sub_eq_zero.1 (congrArg Subtype.val e))))))
      ⟨_, Frame.part_off o q⟩
    have := (k.model (Frame.part_fit_acr_of_split o s)).act g x m (Submodule.mem_sup_right m.2)
    rw [e, eps_Γ g (A.split _ a (frob_mem v)), Units.val_one, one_mul] at this
    rw [← (Frame.part o).eval_basisElement k.T x, ← show k.r g⁻¹ * (m * k.r g) - m = (Frame.part o).el k.T (some q) from congrArg Subtype.val hm, map_sub, ← this, sub_self]
  rw [show x = x none • algebraMap Λ κ ∘ Pi.single none 1 by ext (_ | q) <;> simp [z]]
  have M := l.model (Frame.part_fit_acr_of_split o s₀)
  refine Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ fun t mt => M.ext fun m c => ?_))
  rw [M.act t _ m c, eps_Γ t (A.split _ a mt), Units.val_one, one_mul, Frame.ev_single]
  exact sub_eq_zero.1 (s₀.conj c (can₂ l.r t) o o .rfl)

end ArtinAllFields.EF.LocalAtP.TwistedMatrixFreeness.Fam
