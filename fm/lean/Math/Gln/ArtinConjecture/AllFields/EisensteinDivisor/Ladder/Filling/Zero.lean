import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Arithmetic
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FlagFilling
open ArtinSoluble Gal IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R R' : Type} [CommRing O] [IsCoef p O] [CommRing A]
  [CommRing R] [IsLocalRing R] [Algebra A R] [CommRing R'] [IsLocalRing R'] [Algebra A R'] {n : ℕ} {S : F.Lev}
  {x x' : Pt O (S.Tor (n + 1)) R} {γ : Fin (n + 1) → Fin (n + 1) → F.G} {w : Bool → S.primes}
  [CA.IsCNL A] [IsArtinianRing R] {D : Dat S n R} (h : IsDef A x γ D)
include h
namespace IsDef

theorem global (I : Finset (Fin (n + 1))) (χ : F.G →* R) (ψ : S.H →* R) (c : IsCont A χ) (u : ∀ g ∈ inertiaOff F.G S.set, χ g = 1)
    (r : ∀ g, residue R (χ g) = ∏ i ∈ I, residue R (globalCharacterAt x i g))
    (l : ∀ v : S.primes, ∀ g ∈ Dec v.1, χ g = ψ (S.loc v.1.place g)) {a g} (e : S.art a = S.toCl g) : χ g = ψ a := by
  obtain ⟨ω, hω⟩ : ∃ ω : S.LevelClassGroup →* R, ∀ g, ω (S.toCl g) = ∏ i ∈ I, globalCharacterAt x i g :=
    ⟨⟨⟨fun c => ∏ i ∈ I, ch x i (S.sec c), by simp⟩, by simp [Finset.prod_mul_distrib]⟩, fun _ => rfl⟩
  obtain ⟨m, nil⟩ := exists_nil R
  obtain ⟨φ, (hφ : ∀ g, _ = χ g * ω (S.toCl g)⁻¹)⟩ := exists_desc F.K.isClosed (T := S.set) (m := m) (χ * ω.comp S.toCl.toMonoidHom⁻¹)
    ((c.mul (((IsCont.prod I fun i _ => isCont_gchr_of_artinian (p_mem h.seed) h.top i).comp continuous_inv).congr
      fun g => (hω g⁻¹).symm)).isClosed_eq (.const 1))
    (fun g => (sub_eq_zero.1 (nil _ (pow_sub_one_mem (p_mem h.seed) ((residue_eq_zero_iff (1 - χ g * ω (S.toCl g)⁻¹)).1 (by
      rw [map_sub, map_mul, r, ← map_prod, ← hω, ← map_mul, ← map_mul]; simp)) m))).symm)
    fun g m => show χ g * ω (S.toCl g)⁻¹ = 1 by simp [u g m, toCl_unr m]
  have k (g) : (φ * ω) (S.toCl g) = χ g := by rw [MonoidHom.mul_apply, hφ, mul_assoc, ← map_mul]; simp
  rw [← k, ← e]
  exact FlagFilling.hom_ext (f := (φ * ω).comp S.art.toMonoidHom) (fun v g m => by
    rw [← l v g m, ← k, ← S.artin_loc (S.mem_primes.1 v.2) g m]; rfl) a

theorem cut_mul (j) {a} (ha : a ∈ S.U) : cut x j a * (1 - D.t j * D.θ a j) = 1 := by
  let χ : F.G →* R := ⟨⟨fun g => (D.x g).a D.t j, by simp [h.one]⟩, by simp [h.mul]⟩
  refine (h.global {i | j.1 < i.1} χ ⟨⟨fun a => cut x j a * (1 - D.t j * D.θ a j), by simp [h.θ_tors 1 .one]⟩,
    fun _ _ => by simp only [h.θ_mul, map_mul]; ring⟩ (h.cont.a _ j) (fun g m => by simp [χ, h.unr g m]) (fun g => ?_) (fun v g m => ?_)
    (a := a) (g := 1) ha).symm.trans χ.map_one
  · show residue R (_ - _) = _
    simp only [map_sub, map_mul, (residue_eq_zero_iff _).2 (h.t_mem j), zero_mul, sub_zero, res_minor h.t_mem, h.res_diag]; rfl
  · show (D.x g).a D.t j = cut x j _ * _
    rw [← (h.uni v).a_unipotentConj, ← Dat.loc, El.a, (h.loc v g m).minor, (h.loc v g m).e, aft_ch_eq_cut]; ring

section
variable (h0 : D.t = 0)
include h0

theorem ch_eq_diagonal_entry {a g} (e : S.art a = S.toCl g) (i) : ch x i a = (D.x g).y i i :=
  (h.global {i} ⟨⟨fun g => (D.x g).y i i, by simp [h.one]⟩, by simp [h.mul, h0, omul_zero_diag₂]⟩ (ch x i) (h.cont.y i i)
    (fun g m => by simp [h.unr g m]) (fun g => (h.res_diag g i).trans (by rw [Finset.prod_singleton]; rfl))
    (fun v g m => by simpa [h0, omul_zero_diag₂, (h.uni v).2, (h.loc v g m).diag] using congr($(h.flag_y v g) i i)) e).symm

theorem diag_zero (g i) : (D.x g).y i i = globalCharacterAt x i g := (h.ch_eq_diagonal_entry h0 ((BaseChange₃.hypU_of_full h.seed.large.toFull).artin_section _) i).symm

theorem loc_zero {v : S.primes} {g} (m : g ∈ Dec v.1) (i) : ch x i (S.loc v.1.place g) = globalCharacterAt x i g :=
  (h.ch_eq_diagonal_entry h0 (S.artin_loc (S.mem_primes.1 v.2) g m) i).trans (h.diag_zero h0 g i)

theorem adj_zero {v : S.primes} {g} (m : g ∈ Dec v.1) {i l} (a : Adj i l) :
    (D.loc v g).y i l = (D.x g).y i l + D.k v i l * (globalCharacterAt x i g - globalCharacterAt x l g) := by
  have := congr($(h.flag_y v g) i l)
  simp only [h0, omul_zero_adjacent a, (h.uni v).2, (h.loc v g m).diag, h.loc_zero h0 m, h.diag_zero h0] at this
  linear_combination -this

theorem isSel {i l} (a : Adj i l) : IsSel A x i l fun g => (D.x g).y i l := by
  refine ⟨fun g g' => by simp [h.mul, h0, omul_zero_adjacent a, h.diag_zero h0], h.cont.y i l,
    fun g m => by rw [h.unr g m]; exact Matrix.one_apply_ne (by unfold Adj at a; omega), fun v hv o => ?_⟩
  replace o : Out (sd v) i l := by rwa [sd, if_pos hv]
  lift v to S.primes using S.mem_primes.2 (S.isLevel.2 hv)
  exact ⟨-D.k v i l, fun g m => by linear_combination (h.loc v g m).tri i l o - h.adj_zero h0 m a⟩

theorem zeta_zero (hp : (p : R) = 0) (j : Fin n) : (x.pull (S.glob j.castSucc / S.glob j.succ)).zp S.zeta = 0 ∧
    ∀ a ∈ S.U, D.θ a j = 0 → (x.pull (S.glob j.castSucc / S.glob j.succ)).zp (S.zetaDifferential (S.kummerClass a)) = 0 := by
  have a : Adj j.castSucc j.succ := .inl rfl
  have b : Adj j.succ j.castSucc := .inr rfl
  obtain ⟨ω, hω⟩ : ∃ ω : F.G →* R, ∀ g, ∏ i : Fin (n + 1) with j.1 + 1 < i.1, globalCharacterAt x i g = ω g :=
    ⟨∏ i : Fin (n + 1) with j.1 + 1 < i.1, globalCharacterAt x i, by simp⟩
  have inv (χ : F.G →* R) (g) : χ g * χ g⁻¹ = 1 := by rw [← map_mul]; simp
  have c := isCont_gchr_of_artinian (p_mem h.seed) h.top
  refine link (θ := (D.θ · j)) (e := fun g => (D.x g).e j * (globalCharacterAt x j.succ g⁻¹ * ω g⁻¹)) h.seed h.top hp rfl (h.isSel h0 a) (h.isSel h0 b)
    ⟨_, h.arrow _ _ a⟩ ⟨_, h.arrow _ _ b⟩ (fun g g' => ?_)
    ((h.cont.e j).mul (((c _).mul ((IsCont.prod _ fun i _ => c i).congr hω)).comp continuous_inv))
    (fun g m => by simp [h.unr g m]) (by simp [h.θ_mul, h0]) fun v hv => ?_
  · have mi (g) : minor 0 j (D.x g).y = globalCharacterAt x j.succ g * ω g := by simp only [minor_zero, h.diag_zero h0, ← hω]; exact aft_eq_mul_prod j _
    simp only [h.mul, groupLaw₂, h0, mi, defect_zero, h.diag_zero h0, Finset.prod_mul_distrib, hω, mul_inv_rev, map_mul, Pi.zero_apply]
    have k := inv (globalCharacterAt x j.succ * ω)
    simp only [MonoidHom.mul_apply] at k
    linear_combination (D.x g').e j * (globalCharacterAt x j.succ g'⁻¹ * ω g'⁻¹) * k g + (D.x g).e j * (globalCharacterAt x j.succ g⁻¹ * ω g⁻¹) * k g' +
      (D.x g).y j.succ j.castSucc * (D.x g').y j.castSucc j.succ * globalCharacterAt x j.succ g⁻¹ * globalCharacterAt x j.succ g'⁻¹ * (ω g * ω g⁻¹ * inv ω g' + inv ω g)
  lift v to S.primes using hv
  refine ⟨D.k v j.succ j.castSucc - D.k v j.castSucc j.succ, fun g m => ?_⟩
  have e := h.flag_e v g j
  have l := h.loc v g m
  have u := h.uni v
  simp only [h0, defect_zero, u.2, l.diag, l.e, h.loc_zero h0 m, h.diag_zero h0, mul_one, one_mul, aft_eq_mul_prod, hω, h.adj_zero h0 m a] at e
  have k := inv (globalCharacterAt x j.succ * ω) g
  simp only [MonoidHom.mul_apply] at k
  generalize sd v.1 = s at l u
  cases s
  · have z := l.tri j.castSucc j.succ (by simp [Out])
    rw [h.adj_zero h0 m a] at z
    simp only [u.1 j.succ j.castSucc (by simp [Out]), cond_false] at e ⊢
    exact ⟨by linear_combination z, by
      linear_combination -(globalCharacterAt x j.succ g⁻¹ * ω g⁻¹) * e - D.θ (S.loc v.1.place g) j * k +
        (D.x g).y j.succ j.castSucc * D.k v j.castSucc j.succ * globalCharacterAt x j.succ g⁻¹ * inv ω g⟩
  · have z := l.tri j.succ j.castSucc (by simp [Out])
    rw [h.adj_zero h0 m b] at z
    simp only [u.1 j.castSucc j.succ (by simp [Out]), cond_true] at e ⊢
    exact ⟨by linear_combination z, by
      linear_combination -(globalCharacterAt x j.succ g⁻¹ * ω g⁻¹) * e - D.θ (S.loc v.1.place g) j * k -
        (D.x g).y j.castSucc j.succ * D.k v j.succ j.castSucc * globalCharacterAt x j.succ g⁻¹ * inv ω g⟩

theorem on_zero (hp : (p : R) = 0) {Th : Theory E O} (P : Th.ComplexesTheorems) : Th.IsPointOfSheet x := by
  have nr : S.Near x := .of_complete h.seed.seed
  refine ⟨nr, (sup_eq_bot_iff.1 ((P.sheet_sup_sums h.seed.large nr).trans ((Ideal.map_eq_bot_iff_le_ker _).2 ?_))).1⟩
  refine sup_le (sup_le (iSup_le fun i => IU_le_ker_iff.2 fun a ha => Units.ext ?_) ((Pt.augIdeal_le_ker x).2 fun a ha => ?_))
    (iSup₂_le fun i j => iSup₂_le fun lt z => ?_)
  · exact (h.ch_eq_diagonal_entry h0 (a := a) (g := 1) ha i).trans (by simp [h.one])
  · rw [← Finset.univ_prod_mulSingle a, map_prod]
    exact Finset.prod_eq_one fun i _ => Units.ext (h.x_tors _ (IsOfFinOrder.apply ha i) i)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt lt)
  obtain ⟨_, -, -, k⟩ := h.seed.seed.seed j.succ (by simp)
  obtain rfl := (k i lt z).trans (k j.castSucc Fin.castSucc_lt_succ (h.seed.chain _ _ rfl)).symm
  obtain ⟨a, b⟩ := h.zeta_zero h0 hp j
  obtain ⟨s, hs, o, -, e, -⟩ := BaseChange₃.exists_root h.seed.large.toFull
  refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.pair_subset a ?_))
  exact (BaseChange₃.dzeta_σ_mem (𝔭 := RingHom.ker (x.pull (S.glob j.castSucc / S.glob j.succ)).zp) ((map_natCast _ _).trans hp)).1
    (e ▸ b s hs (h.θ_tors s (orderOf_ne_zero_iff.1 (o ▸ Nat.cast_ne_zero.1 F.cast_q_ne_zero)) j))

end

theorem isUnit_θ {j : Fin n} {a} (ha : S.IsChartUnit x.centre j.succ a) : IsUnit (D.θ a j) :=
  (residue_ne_zero_iff_isUnit _).1 fun z => ha.2 j.castSucc Fin.castSucc_lt_succ (h.seed.chain _ _ rfl)
    ((residue_eq_zero_iff _).1 ((h.res.zeta_zero (res_t h.t_mem) (p_res h.seed) j).2 a ha.1 z))

theorem t_zero {a : Fin n → S.H} (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (e : ∀ j, ch x j.succ (a j) = 1) : D.t = 0 := by
  ext j
  induction j using WellFoundedGT.induction with | _ j ih
  suffices c : cut x j (a j) = 1 by simpa [c, (h.isUnit_θ (ha j)).mul_left_eq_zero] using h.cut_mul j (ha j).1
  rw [← aft_ch_eq_cut, aft_eq_mul_prod, e, one_mul]
  by_cases l : j.1 + 1 < n
  · have := h.cut_mul ⟨_, l⟩ (ha j).1
    rwa [ih ⟨_, l⟩ (Nat.lt_succ_self _), Pi.zero_apply, zero_mul, sub_zero, mul_one] at this
  · exact Finset.prod_eq_one fun i m => by have := (Finset.mem_filter.1 m).2; omega

end IsDef
end ArtinAllFields.EisensteinLadder.FlagFilling
