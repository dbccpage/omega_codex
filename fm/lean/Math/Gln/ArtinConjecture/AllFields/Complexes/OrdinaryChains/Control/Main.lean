import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Control.FibreRetract
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Cx.OrdinaryControl
open Matrix Module Ch Lc Topology
variable {p n N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
  {𝓘 : Types} {b : Bool}
open Bd
attribute [local irreducible] lv nm

theorem eq_one_of_tri {k : Type} [Field k] {M : Matrix (Fin n) (Fin n) k} (tri : M.BlockTriangular id) (diag : ∀ i, M i i = 1) {q : ℕ} (ne : (q : k) ≠ 0)
    (e : M ^ q = 1) : M = 1 := by
  have sq := (Polynomial.separable_X_pow_sub_C (1 : k) ne one_ne_zero).squarefree.squarefree_of_dvd (minpoly.dvd k M (by simp [e]))
  have := M.minpoly_dvd_charpoly
  simp only [M.charpoly_of_upperTriangular tri, diag, Finset.prod_const] at this
  simpa [minpoly.dvd_iff, sub_eq_zero] using sq.isRadical _ _ this

theorem stb_le_hb : BorelIwasawa.standardFlagStabilizer p (n + 1) S ≤ hb p n S := fun _ h => mem_hyperplaneLevel.2 ((BorelIwasawa.mem_stb_iff_part_mem.1 h).imp_left fun t => mem_hyperplaneParabolic.2 fun j => t (Fin.castSucc_lt_last j))

theorem keeps_of_mem_stb {g} (h : g ∈ BorelIwasawa.standardFlagStabilizer p (n + 1) S) : End.Keeps X S 𝓘 g := End.keeps_tri fun v hv => by
  have := BlockTriangular.map (ev v) (BorelIwasawa.mem_stb_iff_part_mem.1 h).1
  rwa [map_part, if_pos hv] at this

theorem keeps_of_mem_hyperplaneLevel (lev : IsLev p S) (e : 𝓘.all = ∅) {g} (h : g ∈ hb p n S) : End.Keeps X S 𝓘 g := fun E F a => by
  obtain ⟨⟨w, m, eq⟩, c⟩ := mem_hyperplaneLevel.1 h
  have tri : (rad true w * levi (1, m.2)).val.BlockTriangular id :=
    End.tri_succ (fun i j lt => by simp [mul_apply, Fin.sum_univ_castSucc, lt.ne']) (mem_hyperplaneParabolic.1 ⟨_, _, rfl⟩)
  rw [show a * g = a * (rad true w * levi (1, m.2)) * levi (m.1, 1) * part Sᶜ (part Sᶜ g) by
      rw [mul_assoc a, mul_assoc (rad true w), ← map_mul, Prod.mk_mul_mk, one_mul, mul_one, ← eq, part_part, Set.inter_self, mul_assoc, part_mul_compl],
    keeps_of_mem_stb (BorelIwasawa.part_compl_mem_stb_of_mem_cong c), End.keeps_levi lev e]
  exact End.keeps_tri (fun v _ => tri.map (ev v)) E F a

theorem exists_ind {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U : ℕ → Subgroup G} (t : Ind.Tower U) {B : Subgroup G}
    {χ : B →* Rˣ} (lc : IsLocallyConstant χ) (w : W) : ∃ f, Ind.IsInd χ f ∧ f 1 = w := by
  obtain ⟨V, hV, le⟩ := (mem_nhds_subtype _ _ _).1 (lc.eventually_eq 1)
  obtain ⟨i, hi⟩ := t.small V hV
  obtain ⟨f, on, left, supp, key⟩ := exists_extend (R := R) (U := U i) (φ := fun h => χ h • w) fun k m h => by
    rw [map_mul, show χ k = χ 1 from le (hi _ m), map_one, one_mul]
  refine ⟨f, ⟨fun a h => ?_, Ind.lc_of_smooth ((t.nhds i).mono left), _, t.isCompact i, fun a ne => ?_⟩, by simpa using on 1⟩
  · obtain ⟨r, k, H₁, H⟩ := key a
    rw [H h h.2, H₁, map_mul, mul_comm, mul_smul, smul_comm r]
  · obtain ⟨u, hu, h, m, rfl⟩ := supp a ne
    exact ⟨⟨_, inv_mem m⟩, by simpa⟩

theorem isSheaf_ps [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ) : IsSheaf (X.ps W S δ) (BorelIwasawa.standardFlagStabilizer p N S) := by
  refine ⟨fun _ h => h.2.2.1, fun _ h => ((BorelIwasawa.mem_ps X).1 h).cpt, fun U o sat f h => ?_⟩
  rw [BorelIwasawa.mem_ps] at h ⊢
  exact ⟨fun a g => by simp only [Set.indicator_apply, sat a g g.2, h.eqv, smul_ite_zero], ((LocallyConstant.mk f h.lc).indicator o).2,
    h.cpt.imp fun _ => And.imp_right fun H a ne => H a (Set.indicator_apply_ne_zero.1 ne).2⟩

theorem wt_torsion [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ) {t : Fin N → (Af K)ˣ} {k : ℕ} (e : t ^ p ^ k = 1) :
    (∀ T i, eps p T R (part S (t i)) = 1) ∧ (X.wt S δ t)⁻¹ = ∏ i, δ i (part S (t i)) := by
  have one (T i) : eps p T R (part S (t i)) = 1 := eps_torsion X T (k := k) (by rw [← map_pow, ← Pi.pow_apply, e]; exact map_one _)
  exact ⟨one, by simp [Side.wt, one]⟩

variable (lev : IsLev p S) (pos : n ≠ 0) (pr : IsProper n 𝓘) {Δ : Subgroup (GeneralLinearOver K (n + 1))} [Finite Δ] (pg : IsPGroup p Δ) {k : ℤ} (lt : 2 * n + 4 < k)
include lev pos pr pg lt

theorem exact_finite {𝒮 : Submodule R (GA K (n + 1) → W)} {B} (le : B ≤ hb p n S) (cl : IsClosed (B : Set (GA K (n + 1)))) (sh : IsSheaf 𝒮 B)
    (keeps : ∀ g ∈ B, End.Keeps X S 𝓘 g) (left : ∀ f ∈ 𝒮, ∀ g, (fun a => f (g * a)) ∈ 𝒮) (val : (X.sys 𝒮 (X.allow S (step n 𝓘 {b}))).Valid)
    {V : Type} [AddCommGroup V] [Module R V] (ρ : Representation R B V) (e : 𝒮 →ₗ[R] V) (surj : Function.Surjective e)
    (eqv : ∀ (g : B) (f f' : 𝒮), (∀ a, f'.1 a = f.1 (g.1⁻¹ * a)) → e f' = ρ g (e f)) (ker : ∀ f, e f = 0 ↔ ∀ g ∈ B, f.1 g = 0)
    (ac : ∀ (G : Type) [Group G] [Finite G] (κ : G →* B), IsPGroup p G →
      (∀ g, (∀ v ∈ X.P, evG v (lv (Subgroup.inclusion le (κ g))).1 = 1) → g = 1) → Acyclic (ρ.comp κ)) :
    ExactAt ((X.sys 𝒮 (X.allow S (step n 𝓘 {b}))).res Δ.subtype).Ch k := by
  have fn : IsFunctionSystem (fun (γ : GeneralLinearOver K (n + 1)) (i : SubspaceFlagVertex K (n + 1)) => γ • i) X.emb 𝒮 (X.alive (X.allow S (step n 𝓘 {b}))) :=
    ⟨val, fun _ _ l _ h F sh => h F fun v m => sh v (l m), fun _ _ _ => BorelIwasawa.inv_mul_mem_support_of_smul X⟩
  have sat (s) : Sat B (X.alive (X.allow S (step n 𝓘 {b})) s) := fun a g m => forall₂_congr fun F _ => keeps g m _ F a
  refine (fn.res Δ).exactAt BorelIwasawa.tower cl sh (fun s => ⟨?_, sat s⟩) fun a => ?_
  · simp only [Side.alive, Set.setOf_forall]
    exact isClosed_biInter fun F _ => X.isClosed_allows lev.finite (X.isSupp_allow lev) F
  have val := ((fn.res Δ).res _).inter (fibre_stable (e := X.emb.comp Δ.subtype) (B := B) a)
  have mem (g : Sys.Shapiro.cosetStabilizer₂ (X.emb.comp Δ.subtype) B a) : a⁻¹ * X.emb g.1.1 * a ∈ B := (Sys.Shapiro.mem_fixer (e := X.emb.comp Δ.subtype) (L := B)).1 g.2
  generalize Sys.Shapiro.cosetStabilizer₂ (X.emb.comp Δ.subtype) B a = G at val mem ⊢
  obtain ⟨κ, hκ⟩ : ∃ κ : G →* B, ∀ g, (κ g).1 = a⁻¹ * X.emb g.1.1 * a :=
    ⟨.mk' (fun g => ⟨_, mem g⟩) fun _ _ => Subtype.ext (by simp [mul_assoc]), fun _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : (GA K (n + 1) → W) → V, ∀ f (h : f ∈ 𝒮), E f = e ⟨_, left f h a⟩ :=
    ⟨fun f => if h : f ∈ 𝒮 then e ⟨_, left f h a⟩ else 0, fun _ h => dif_pos h⟩
  refine exact_point (X := X) (b := b) (ρ := ρ.comp κ) (e := E) (a := a) lev pos pr (Δ.subtype.comp G.subtype)
    ⟨val, fun _ => ⟨fun f hf g hg => ?_, fun r f hf => ?_⟩, fun _ w => ?_, fun g _ f hf => ?_, fun s f hf => ?_⟩ (fun g F => mt fun al => ?_) rfl
    (fun g => last_row_eq_zero_of_mem_hb (le (mem g))) (fun H free => ac H (κ.comp H.subtype) ((pg.to_subgroup G).to_subgroup H) fun g one =>
      Subtype.ext (Subtype.ext (Subtype.ext (free g g.2 (reflection_of_leviPart_eq_one lev (hκ g) one))))) lt
  · rw [hE f hf, hE g hg, hE _ (add_mem hf hg), ← map_add]; rfl
  · rw [hE f hf, hE _ (𝒮.smul_mem r hf), ← map_smul]; rfl
  · obtain ⟨f, rfl⟩ := surj w
    exact ⟨_, left f f.2 a⁻¹, by rw [hE _ (left f f.2 a⁻¹)]; simp only [inv_mul_cancel_left]⟩
  · rw [hE f hf]
    exact (hE _ (left f hf (X.emb g.1.1)⁻¹)).trans (eqv (κ g) _ _ fun x => by simp [hκ, mul_assoc])
  · rw [hE f hf, ker, or_iff_not_imp_right]
    refine ⟨fun z no g m => z (a * g) ⟨(sat s a g m).2 fun F sh => by_contra fun h => no ⟨F, h, sh⟩, by simpa⟩, fun z x ⟨al, m⟩ => ?_⟩
    rw [← mul_inv_cancel_left a x] at al ⊢
    exact z (fun ⟨F, h, sh⟩ => h ((sat s a _ m).1 al F sh)) _ m
  · rw [← keeps _ (mem g), mul_assoc, mul_inv_cancel_left] at al
    exact al.imp (map_eq_bot_iff (Tr.moveIso g.1.1)).1 (.imp (map_eq_top_iff (Tr.moveIso g.1.1)).1 (X.pos_move g.1.1 F a).subst)

variable [Algebra ℤ_[p] R]

theorem exact_smooth (nil : IsNilpotent (p : R)) (all : 𝓘.all = ∅) {π : Submodule R (GA K n → W)}
    (free : ∀ Δ : Subgroup (GA K n), Finite Δ → IsPGroup p Δ → (∀ x ∈ Δ, part X.P x = 1 → x = 1) →
      ∀ ρ : Representation ℤ Δ (coef S (cong p K n) π), (∀ x f a, (ρ x f).1 (x * a) = f.1 a) → Vanishes ρ 0) :
    ExactAt ((X.high S π 1 𝓘 {b}).res Δ.subtype).Ch k := by
  refine exact_finite lev pos pr pg lt le_rfl isClosed_hyperplaneLevel isSheaf_ind (fun _ => keeps_of_mem_hyperplaneLevel lev all) (fun _ => BorelIwasawa.coef_left) (BorelIwasawa.valid_sys X) (fibreRep X S π)
    (LinearMap.submoduleMap _ _) (LinearMap.submoduleMap_surjective _ _) (fun g f f' e => Subtype.ext (funext fun a => e a))
    (fun f => Subtype.ext_iff.trans (funext_iff.trans Subtype.forall)) fun G _ _ κ pg one => acyclic_fibre lev nil pg κ ?_
  change ∀ g, (∀ v ∈ X.P, evG v ((MonoidHom.fst _ _).comp (lv.comp κ) g) = 1) → g = 1 at one
  generalize (MonoidHom.fst _ _).comp (lv.comp κ) = m at one ⊢
  have inj : Function.Injective m := (injective_iff_map_eq_one m).2 fun g e => one g (by simp [e])
  refine acyclic_of _ (MonoidHom.ofInjective inj) fun σ hσ => free _ (.of_equiv _ (MonoidHom.ofInjective inj).toEquiv)
    (pg.of_equiv (MonoidHom.ofInjective inj)) ?_ σ ((MonoidHom.ofInjective inj).surjective.forall.2 fun g f a => ?_)
  · rintro _ ⟨g, rfl⟩ e
    rw [one g fun v hv => by simpa [hv] using congrArg (evG v) e, map_one]
  · simp only [hσ, MonoidHom.comp_apply, leftRep_apply, MonoidHom.ofInjective_apply, inv_mul_cancel_left]

omit pos pr pg lt in
theorem evG_lv_eq_one_of_pow_eq_one {h : hb p n S} {t} (tri : X.IsTri (part S h.1) t) {q : ℕ} (ne : q ≠ 0) (e : h ^ q = 1) {v}
    (one : ∀ i : Fin n, evU v (t i.castSucc) = 1) : evG v (lv h).1 = 1 := by
  obtain ⟨tri, dg⟩ := (BorelIwasawa.isTri_iff X).1 tri
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  refine Units.ext (eq_one_of_tri (fun i j lt => ?_) (fun i => ?_) (Nat.cast_ne_zero.2 ne) ?_)
  · rw [val_evalGL, (leviPart_val h).1, map_apply, submatrix_apply, @tri i.castSucc j.castSucc lt, map_zero]
  · rw [val_evalGL, (leviPart_val h).1, map_apply, submatrix_apply, dg, ← val_evalUnits]; simp [one]
  · rw [← Units.val_pow_eq_pow_val, ← map_pow, ← Prod.pow_fst, ← map_pow, e]; simp

theorem exactAt_high_flagged_res {δ : Fin n → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ)
    (free : ∀ Δ : Subgroup (Fin n → (Af K)ˣ), Finite Δ → IsPGroup p Δ → (∀ t ∈ Δ, (∀ i, part X.P (t i) = 1) → t = 1) →
      ∀ ρ : Representation ℤ Δ W, (∀ t w, ρ t w = (∏ i, δ i (part S (t.1 i)) : R) • w) → Vanishes ρ 0) :
    ExactAt ((X.high S (X.principalSeriesAt W S δ) 1 𝓘 {b}).res Δ.subtype).Ch k := by
  obtain ⟨δ', init, last⟩ : ∃ δ' : Fin (n + 1) → (Af K)ˣ →* Rˣ, (∀ i : Fin n, δ' i.castSucc = (eps p .univ R)⁻¹ * δ i) ∧ δ' (.last n) = 1 :=
    ⟨Fin.snoc (fun i => (eps p .univ R)⁻¹ * δ i) 1, by simp⟩
  have hδ' : IsChar p S δ' := ⟨lev, hδ.nil, Fin.forall_fin_succ'.2 ⟨fun i => by
    rw [init]; exact ((eps_smooth .univ hδ.nil X.totallyComplex).comp_continuous (continuous_part S)).inv.mul (hδ.smooth i), by rw [last]; exact .const 1⟩⟩
  have E := X.principalSeriesAt_succ (W := W) lev δ'
  simp only [init, last, mul_inv_cancel_left] at E
  rw [Side.high, ← E]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation R (BorelIwasawa.standardFlagStabilizer p (n + 1) S) W, ∀ g w, ρ g w = (BorelIwasawa.chi X S δ' g)⁻¹ • w :=
    ⟨(DistribMulAction.toModuleEnd R W).comp (BorelIwasawa.chi X S δ')⁻¹, fun _ _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : X.ps W S δ' →ₗ[R] W, ∀ f, e f = f.1 1 := ⟨LinearMap.proj 1 ∘ₗ (X.ps W S δ').subtype, fun _ => rfl⟩
  have on (f : X.ps W S δ') (g : BorelIwasawa.standardFlagStabilizer p (n + 1) S) : f.1 g = BorelIwasawa.chi X S δ' g • e f := by rw [he, ← ((BorelIwasawa.mem_ps X).1 f.2).eqv, one_mul]
  refine exact_finite lev pos pr pg lt stb_le_hb BorelIwasawa.isClosed_stb_coe (isSheaf_ps δ') (fun _ => keeps_of_mem_stb) (fun _ => BorelIwasawa.coef_left) (BorelIwasawa.valid_sys X) ρ e
    (fun w => ?_) (fun g f f' h => by rw [he f', h, mul_one, hρ, ← map_inv, ← on, Subgroup.coe_inv])
    (fun f => ⟨fun z g m => by rw [on f ⟨g, m⟩, z, smul_zero], fun z => (he f).trans (z 1 (one_mem _))⟩) fun G _ _ κ pg one => ?_
  · obtain ⟨f, hf, h⟩ := exists_ind BorelIwasawa.tower (BorelIwasawa.chi_smooth X hδ') w
    exact ⟨⟨f, (BorelIwasawa.mem_ps X).2 hf⟩, (he _).trans h⟩
  obtain ⟨t, ht⟩ : ∃ t : BorelIwasawa.standardFlagStabilizer p (n + 1) S →* Fin (n + 1) → (Af K)ˣ, ∀ h : BorelIwasawa.standardFlagStabilizer p (n + 1) S, X.IsTri (part S h.1) (t h) :=
    ⟨(BorelIwasawa.tor X).comp (((part S).comp (BorelIwasawa.standardFlagStabilizer p (n + 1) S).subtype).codRestrict _ fun h => h.2.1), fun h => BorelIwasawa.isTri_tor X ⟨_, h.2.1⟩⟩
  obtain ⟨m, hm⟩ : ∃ m : G →* Fin n → (Af K)ˣ, ∀ g i, m g i = t (κ g) i.castSucc :=
    ⟨.pi fun i => (Pi.evalMonoidHom _ i.castSucc).comp (t.comp κ), fun _ _ => rfl⟩
  replace one (g) (h : ∀ i, part X.P (m g i) = 1) : g = 1 := one g fun v hv =>
    evG_lv_eq_one_of_pow_eq_one (h := Subgroup.inclusion stb_le_hb (κ g)) lev (ht (κ g)) (Nat.card_pos (α := G)).ne'
      (by rw [← map_pow, ← map_pow, pow_card_eq_one', map_one, map_one]) fun i => by simpa [hv, hm] using congrArg (evU v) (h i)
  have inj : Function.Injective m := (injective_iff_map_eq_one m).2 fun g e => one g (by simp [e])
  refine acyclic_of _ (MonoidHom.ofInjective inj) fun σ hσ => free _ (.of_equiv _ (MonoidHom.ofInjective inj).toEquiv)
    (pg.of_equiv (MonoidHom.ofInjective inj)) ?_ σ ((MonoidHom.ofInjective inj).surjective.forall.2 fun g w => ?_)
  · rintro _ ⟨g, rfl⟩ e
    rw [one g e, map_one]
  · obtain ⟨j, hj⟩ := pg g
    obtain ⟨ep, wt⟩ := wt_torsion (X := X) (S := S) δ' (t := t (κ g)) (k := j) (by rw [← map_pow, ← map_pow, hj, map_one, map_one])
    rw [hσ, MonoidHom.comp_apply, hρ, BorelIwasawa.chi_eq X (ht _), wt]
    simp [Fin.prod_univ_castSucc, init, last, ep, MonoidHom.ofInjective_apply, hm, Units.smul_def]

end ArtinAllFields.Cx.OrdinaryControl
