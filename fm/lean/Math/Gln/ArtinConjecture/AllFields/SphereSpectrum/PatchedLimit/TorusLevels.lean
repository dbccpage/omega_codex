import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.FiniteToriDefs
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim.ComplexColimit
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
variable {p N n : ℕ} [hp : Fact p.Prime] {α Γ Q : Type} [CommGroup Γ] [CommGroup Q]

theorem incl_norm {a b c : ℕ} [NeZero b] (e : b = a * c) (t : GammaSpaceModel.Lat α b) :
    GammaSpaceModel.Lat.incl α ⟨c, e⟩ (GammaSpaceModel.Lat.norm α a b t) = ∏ j ∈ .range c, GammaSpaceModel.Lat.rot α b (.ofAdd (a * j : ℕ)) t := funext fun x => by
  have dv : a ∣ b := ⟨c, e⟩
  have a0 : a ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne b) dv
  rw [Finset.prod_apply]
  show ∏ y : ZMod b with ZMod.castHom dv (ZMod a) y = ZMod.castHom dv _ x, t y = ∏ j ∈ .range c, t (x - (a * j : ℕ))
  refine (Finset.prod_bij (fun j _ => x - (a * j : ℕ)) (fun j _ => ?_) (fun i hi j hj h => ?_) (fun y hy => ?_) fun _ _ => rfl).symm
  · rw [Finset.mem_filter_univ, map_sub, map_natCast]; simp
  · rw [sub_right_inj, ZMod.natCast_eq_natCast_iff, e] at h
    exact (h.mul_left_cancel' a0).eq_of_lt_of_lt (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
  · obtain ⟨j, hj⟩ : a ∣ (x - y).val := by
      rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom dv (ZMod a)), ZMod.natCast_zmod_val, map_sub, (Finset.mem_filter.1 hy).2, sub_self]
    exact ⟨j, Finset.mem_range.2 (Nat.lt_of_mul_lt_mul_left (hj.symm.trans_lt ((x - y).val_lt.trans_eq e))), by rw [← hj]; simp⟩

variable (p) in
def pows (δ : Γ →* Q) (l : ℕ) : Subgroup Γ := (powMonoidHom (p ^ l)).range.comap δ

theorem mem_pows {δ : Γ →* Q} {l x} : x ∈ pows p δ l ↔ ∃ y, y ^ p ^ l = δ x := Iff.rfl

theorem pows_anti (δ : Γ →* Q) : Antitone (pows p δ) := antitone_nat_of_succ_le fun l _ h =>
  let ⟨y, e⟩ := mem_pows.1 h; mem_pows.2 ⟨y ^ p, by rwa [← pow_mul, ← pow_succ']⟩

variable [TopologicalSpace Γ] [hΓ : IsFiniteZpModule p Γ]

theorem isOpen_pows (δ : Γ →* Q) (l) : IsOpen (pows p δ l : Set Γ) :=
  have := hΓ.isTopologicalGroup
  Subgroup.isOpen_mono (by rintro _ ⟨y, rfl⟩; exact ⟨δ y, (map_pow δ y _).symm⟩) (IsFiniteZpModule.isOpen_range_pow Γ l)

theorem exists_pows [TopologicalSpace Q] [hQ : IsFiniteZpModule p Q] (δ : Γ →* Q) {V : Subgroup Γ} (o : IsOpen (V : Set Γ)) (h : δ.ker ≤ V) : ∃ l, pows p δ l ≤ V := by
  have := hΓ.isTopologicalGroup; have := hΓ.compactSpace
  have := hQ.isTopologicalGroup; have := hQ.compactSpace; have := hQ.totallyDisconnectedSpace
  refine CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun l => (pows p δ l : Set Γ)) (pows_anti δ).directed_ge
    (fun l => Subgroup.isClosed_of_isOpen _ (isOpen_pows δ l)) fun x hx => o.mem_nhds (h (by_contra fun ne => ?_))
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_ne (x := δ x)) (Ne.symm ne)
  obtain ⟨l, hl⟩ := IsFiniteZpModule.exists_pow_mem U.toOpenSubgroup
  obtain ⟨y, e⟩ := Set.mem_iInter.1 hx l
  exact hU (hl y) e

variable {E : ImagQuad p} {L : ℕ → Fld E} {le : ∀ k, L k ≤ L 0} {S : (L 0).Lev}

def Onto (T T' : Tori le S N n) : Prop := ∃ π : T.𝒬 →* T'.𝒬, (∀ x, π (T.g x) = T'.g (π x)) ∧ ∀ k ≤ n, ∀ t, π (T.q k t) = T'.q k t

theorem exists_levels (T : ℕ → Tori le S N n) (hπ : ∀ c, Onto (T (c + 1)) (T c))
    (last : ∃ C, ∀ c ≥ C, T c = T C) (ν : GammaSpaceModel.Lat α (p ^ n) →* (S.above (le n)).Tor N)
    (rot : ∀ c t, (T c).q n (ν (GammaSpaceModel.Lat.rot _ _ (.ofAdd 1) t)) = (T c).g ((T c).q n (ν t))) :
    ∃ (T' : Tori le S N n) (U : Levels (ℕ × ℕ) T'.g) (h : IsNeat T' U) (V : LatMap p α T'.g n), ∀ k (l : k ≤ n) (e : L n ≤ L k),
      (h.grid V l).Fills (((S.above (le n)).toTor (S.above (le k)) N e).toMonoidHom.comp ν) fun c => {t | (T c).q k t = 1} := by
  obtain ⟨C, last⟩ := last
  have on {c c'} (h : c ≤ c') : Onto (T c') (T c) := by
    induction h with
    | refl => exact ⟨.id _, fun _ => rfl, fun _ _ _ => rfl⟩
    | @step m _ ih =>
      obtain ⟨a, a1, a2⟩ := ih
      obtain ⟨b, b1, b2⟩ := hπ m
      exact ⟨a.comp b, fun x => (congrArg a (b1 x)).trans (a1 _), fun k l t => (congrArg a (b2 k l t)).trans (a2 k l t)⟩
  have all (c) : Onto (T C) (T c) := (le_total c C).elim on fun h => by rw [last c h]; exact on le_rfl
  choose π πg πq using all
  let U : Levels (ℕ × ℕ) (T C).g := ⟨fun a => pows p (π a.2) ((T 0).c + a.1), fun a b h x m => by
    obtain ⟨y, e⟩ := mem_pows.1 (pows_anti _ (Nat.add_le_add_left h.1 _) m)
    obtain ⟨t, rfl⟩ := ((T C).range n le_rfl x).2 (by rw [(T C).pow]; rfl)
    obtain ⟨f, -, hf⟩ := on h.2
    exact mem_pows.2 ⟨f y, by rw [← map_pow, e, πq _ n le_rfl, πq _ n le_rfl, hf n le_rfl]⟩,
    fun a x m => let ⟨y, e⟩ := mem_pows.1 m; mem_pows.2 ⟨(T a.2).g y, by rw [πg, ← e, map_pow]⟩⟩
  let V : LatMap p α (T C).g n := ⟨((T C).q n).toMonoidHom.comp ν, rot C⟩
  have mem {k} (l : k ≤ n) (a t) : (T C).q k t ∈ U.U a ↔ t ∈ pows p ((T a.2).q k).toMonoidHom ((T 0).c + a.1) := by
    rw [mem_pows, πq _ k l]; rfl
  refine ⟨T C, U, ⟨fun _ => isOpen_pows _ _, T 0, fun k l c t h => (mem l (0, 0) t).1 (U.anti bot_le h)⟩, V, fun k l e =>
    ⟨fun {c c'} u t => ?_, fun a c => ?_, fun c c' h t m => ?_, fun a c t h => ?_, fun c W h => ?_⟩⟩
  · have : V.ν (GammaSpaceModel.Lat.incl α (pow_dvd_pow p l) (GammaSpaceModel.Lat.norm α _ _ t)) = (T C).q k ((S.above (le n)).toTor _ N e (ν t)) := by
      rw [(T C).norm k l, incl_norm (pow_mul_pow_sub p l).symm, map_prod, Tr.layerNorm, MonoidHom.finset_prod_apply]
      exact Finset.prod_congr rfl fun j _ => by rw [V.rot_nat, pow_mul]; rfl
    exact (mul_one ((V.lower l).pts U c _)).trans (Subtype.ext (congrArg QuotientGroup.mk this))
  · have := (T C).finite.isTopologicalGroup
    have gp (j : ℕ) (x) : π c (((T C).g ^ j) x) = ((T c).g ^ j) (π c x) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, πg, ih]
    obtain ⟨b, hb⟩ := exists_pows ((π c).comp (((T C).g ^ p ^ k).toMonoidHom / MonoidHom.id (T C).𝒬)) (V := ((T C).q k).toMonoidHom.range ⊔ U.U (a, c))
      (Subgroup.isOpen_mono le_sup_right (isOpen_pows _ _)) fun x (m : π c (((T C).g ^ p ^ k) x / x) = 1) => by
        rw [map_div, div_eq_one, gp] at m
        obtain ⟨t, h⟩ := ((T c).range k l _).2 m
        exact Subgroup.mem_sup.2 ⟨(T C).q k t, ⟨t, rfl⟩, x / (T C).q k t, mem_pows.2 ⟨1, by rw [map_div, πq c k l, h]; simp⟩, mul_div_cancel _ _⟩
    refine ⟨a + b, homOfLE ⟨Nat.le_add_right a b, le_rfl⟩, fun ⟨x, m⟩ => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    have m' : ((T C).g ^ p ^ k) x / x ∈ U.U (a + b, c) := QuotientGroup.eq_iff_div_mem.1 m
    obtain ⟨_, ⟨t, rfl⟩, y, hy, rfl⟩ := Subgroup.mem_sup.1 (hb (x := x) (pows_anti (π c) (show b ≤ (T 0).c + (a + b) by omega) m'))
    refine ⟨t, show (V.lower l).pts U _ 1 * _ = _ from ?_⟩
    rw [map_one, one_mul]
    exact Subtype.ext (QuotientGroup.mk_mul_of_mem _ hy)
  · obtain ⟨f, -, hf⟩ := on h
    exact (hf k l t).symm.trans ((congrArg f m).trans f.map_one)
  · exact Subtype.ext ((QuotientGroup.eq_one_iff _).2 ((mem l (a, c) t).2 ⟨1, (one_pow _).trans (Eq.symm h)⟩))
  · obtain ⟨a, ha⟩ := exists_pows ((T c).q k).toMonoidHom (V := W.1) W.isOpen h
    exact ⟨a, fun t z => ha (pows_anti _ (Nat.le_add_left _ _) ((mem l (a, c) t).1 ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val z))))⟩

end ArtinAllFields.SphereSpectrum.Lim.ComplexColimit
