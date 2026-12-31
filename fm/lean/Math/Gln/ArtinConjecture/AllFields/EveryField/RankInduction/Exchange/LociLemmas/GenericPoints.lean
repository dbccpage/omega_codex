import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.CollisionRetract
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.LinearPencil
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.LociLemmas
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
set_option linter.unusedSectionVars false
variable {p n : ℕ} [Fact p.Prime] {O R B : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} [CommRing R] [CommRing B] [Algebra O B]
  {W W' : WildPrime D.K → ℕ → Option ℤ} {Z Z' : WildPrime D.K → Set ℕ} {v : WildPrime D.K} {j : Fin n} {𝔶 𝔭 : Ideal (𝒰 O D.K n)}

scoped instance (priority := high) nontrivial_quot [𝔭.IsPrime] : Nontrivial (_ ⧸ 𝔭) := (Ideal.Quotient.isDomain 𝔭).toNontrivial
attribute [scoped instance] Rep.local_comp
variable (v) in
abbrev fb : Dec v.1 := ⟨frob v.1, frob_mem _⟩

theorem blk_apply (σ : CharacterOrdering D n) (b v) (i : Fin (n + 1)) : (σ.blk b).wt v i = (RankInduction₂.blk D b).wt v (σ v i) := dif_pos i.2
theorem valid (σ : CharacterOrdering D n) (b Z) : (cnd (σ.blk b).wt Z).Valid n := ⟨fun v i hi k hk h e e' =>
  (Cond.Std.valid (𝔠 := RankInduction₂.blk D b) (n := n) (b := b) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩).gap v _ (Fin.is_le _) _ (Fin.is_le _) h
    ((blk_apply σ b v ⟨i, by omega⟩).symm.trans e) ((blk_apply σ b v ⟨k, by omega⟩).symm.trans e'), fun _ h => h.elim⟩

variable (W 𝔶 S) in
structure Ok : Prop where
  U : IsUnobstructed₃ 𝔶 S
  a : ∀ Z, (cnd W Z).At 𝔶

theorem base_δ (U : IsUnobstructed₃ 𝔶 S) (m : v ∈ DistinguishedWildPrimes D) (g i) : mkₐ O 𝔶 ((uS O D.K n).δ v g i) = 1 :=
  Ideal.Quotient.eq.2 (U.ge (Ideal.mem_sup_right (Ideal.subset_span ⟨v, m, g, i, rfl⟩)))

theorem ok_ordered_block_weight (U : IsUnobstructed₃ 𝔶 S) (σ : CharacterOrdering D n) (b) : Ok S (σ.blk b).wt 𝔶 := by
  have e {r} (h : Cond.Eqn O (.diag { zero := .univ, modp := True }) (uS O D.K n).toLoc r) : mkₐ O 𝔶 r = 0 := eq_zero_iff_mem.2 (U.ge (FlaggedLoci.mem_core h))
  refine ⟨U, fun Z => ⟨valid σ b Z, (ideal_le.2 ⟨e .w, fun v g i k o => e (.tri v g i k o), fun v g i => sub_eq_zero.1 (e (.chr v g i)), fun v g j h => e (.tors v g j h),
    fun v g i h a _ => ?_, fun v g i k a => e (.cut v g i k (FlaggedLoci.across_univ (FlaggedLoci.across_ne a)))⟩).trans (ker_mk (O := O) 𝔶).le⟩⟩
  rw [blk_apply, FlaggedLoci.blk_wt] at a
  have := e (.modp _ trivial (FlaggedLoci.eps_mem (O := O) g.1 h))
  rw [AlgHom.commutes, map_sub, map_one, sub_eq_zero] at this
  exact (base_δ U a.1.1 g i).trans this.symm

theorem isCNL_quotient_of_nice {𝔠 : Cond D.K} (N : Nice (𝔠.all O n S) 𝔭 𝔶) : IsCNL (_ ⧸ 𝔭) := Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := sols O n S) (le_sup_left.trans N.ge) le_rfl N.prime

theorem algebraMap_padicIntHom_eq_zero_iff [IsDomain B] (h : (p : B) ≠ 0) {x : ℤ_[p]} : algebraMap O B (padicIntHom p O x) = 0 ↔ x = 0 := ⟨fun e => by_contra fun n => by
  rw [PadicInt.unitCoeff_spec n] at e
  simp only [map_mul, map_pow, map_natCast] at e
  exact mul_ne_zero (((Units.isUnit _).map _).map _).ne_zero (pow_ne_zero _ h) e, by simp +contextual⟩
theorem p_ne (h : (p : 𝒰 O D.K n) ∉ 𝔭) : (p : _ ⧸ 𝔭) ≠ 0 := fun e => h (eq_zero_iff_mem.1 (by rwa [map_natCast]))

theorem all_mono (h : ∀ v, Z v ⊆ Z' v) : (cnd W Z).all O n S ≤ (cnd W Z').all O n S := sup_le_sup_left (ideal_mono _ h) _

namespace Ok
variable (K : Ok S W 𝔶)
include K

theorem mono (h : ∀ v, Z v ⊆ Z' v) : (cnd W Z).locus 𝔶 S ≤ (cnd W Z').locus 𝔶 S := locus_mono (ideal_mono _ h) le_rfl K.U K.U (K.a Z).toValid (K.a Z')
theorem nice (h : ∀ v, Z v ⊆ Z' v) : Nice ((cnd W Z).locus 𝔶 S) ((cnd W Z').locus 𝔶 S) 𝔶 := have N := K.U.nice (K.a Z'); ⟨N.prime, K.mono h, N.le, N.avoids⟩
theorem char (Z) : (p : 𝒰 O D.K n) ∉ (cnd W Z).locus 𝔶 S := (K.U.p_mem (K.a Z)).1
theorem t (Z j) : (uS O D.K n).t j ∉ (cnd W Z).locus 𝔶 S := (K.U.t_mem (K.a Z) j).1

section
variable (N : Nice ((cnd W Z).locus 𝔶 S) 𝔭 𝔶)
include N

theorem tan_δ (hp : (p : 𝒰 O D.K n) ∉ 𝔭) {i k : Fin (n + 1)} (ne : i ≠ k) (ν : Dec v.1 →ₜ* Multiplicative ℤ_[p]) (h : W v i ≠ none → ∀ g : Dec v.1, g.1.1 ∈ v.1.place.I → ν g = 1) :
    ∃ d ∈ Tan (mkₐ O 𝔭) ((cnd W Z).locus 𝔶 S), ∀ g, d ((uS O D.K n).δ v g i - (uS O D.K n).δ v g k) = 0 ↔ ν g = 1 := by
  have := N.prime
  have := isCNL_quotient_of_nice (K.U.nice_all (K.a Z) N)
  have := FlaggedLoci.local_mk (O := O) 𝔭
  obtain ⟨ν, rfl⟩ : ∃ μ : ∀ u : WildPrime D.K, Dec u.1 →ₜ* Multiplicative ℤ_[p], μ v = ν := ⟨Pi.mulSingle v ν, Pi.mulSingle_eq_same _ _⟩
  obtain ⟨u, hu, H⟩ := K.U.exists_tan (K.a Z) N
  obtain ⟨d, hd, -, x⟩ := H (mkₐ O 𝔭) (N.ge.trans (ker_mk _).ge) 0 (fun w g m => if w = v ∧ m = i then algebraMap O _ (padicIntHom p O (ν w g).toAdd) else 0)
    ⟨fun _ _ => rfl, fun w g g' => by ext m; simp [ite_add_ite], fun w m => by
      split_ifs; exacts [IsCont.padic (p_mem (mkₐ O 𝔭)) ((algebraMap O _).comp (padicIntHom p O)) (continuous_toAdd.comp (map_continuous (ν w))), .const _],
      fun w g m => by ext; simp [Pres.hom_tors _ m], fun w g m a e => ite_eq_right_iff.2 (by rintro ⟨rfl, rfl⟩; simp [h a g e]), fun _ m => m.elim⟩
  refine ⟨d, hd, fun g => ?_⟩
  have n := ((Group.isUnit g).map (FlaggedLoci.chr (loc_of ((K.U.nice_all (K.a Z) N).ge.trans (ker_mk (O := O) _).ge)) v i)).ne_zero
  simp only [FlaggedLoci.chr_apply, AlgHom.comp_apply, FlaggedLoci.toLoc_δ, mkₐ_eq_mk] at n
  rw [map_sub, x, x, if_pos ⟨rfl, rfl⟩, if_neg fun h => ne h.2.symm, mul_zero, zero_mul, sub_zero]
  exact (mul_eq_zero_iff_right n).trans ((mul_eq_zero_iff_left (mt eq_zero_iff_mem.1 hu)).trans (algebraMap_padicIntHom_eq_zero_iff (p_ne hp)))

theorem tan_edge (hp : (p : 𝒰 O D.K n) ∉ 𝔭) (fr : W v j = none ∨ W v (j + 1) = none) (i) : ∃ d ∈ Tan (mkₐ O 𝔭) ((cnd W Z).locus 𝔶 S),
    ∀ l, d ((uS O D.K n).δ v ((bas v).g l) (ea v j) - (uS O D.K n).δ v ((bas v).g l) (ec v j)) = 0 ↔ i ≠ l := by
  obtain h | h : W v (ea v j) = none ∨ W v (ec v j) = none := by rcases edge v j with h | h <;> simp only [h]; exacts [fr, fr.symm]
  · exact (K.tan_δ N hp (ea_ne_ec v j) ((bas v).l i) (absurd h)).imp fun d h => ⟨h.1, fun l => by rw [h.2, (bas v).dual]; simp⟩
  · exact (K.tan_δ N hp (ea_ne_ec v j).symm ((bas v).l i) (absurd h)).imp fun d h => ⟨h.1, fun l => by rw [← neg_sub, map_neg, neg_eq_zero, h.2, (bas v).dual]; simp⟩

theorem tan_y (z : Dec v.1 → Mat n (_ ⧸ 𝔭)) (cont : ∀ i k, IsCont (_ ⧸ 𝔭) (z · i k))
    (mul : ∀ g h, z (g * h) = ((uS O D.K n).c v g).y.map (mkₐ O 𝔭) * z h + z g * ((uS O D.K n).c v h).y.map (mkₐ O 𝔭))
    (sup : ∀ g i k, z g i k ≠ 0 → i ≠ k ∧ ¬ Out (up v.1) i k ∧ ¬ Across (Z v) i k) : ∃ d ∈ Tan (mkₐ O 𝔭) ((cnd W Z).locus 𝔶 S), ∃ s ≠ 0,
    (∀ g i k, d (((uS O D.K n).c v g).y i k) = s * z g i k) ∧ ∀ u ≠ v, ∀ g i k, d (((uS O D.K n).c u g).y i k) = 0 := by
  have := N.prime
  have := isCNL_quotient_of_nice (K.U.nice_all (K.a Z) N)
  have := FlaggedLoci.local_mk (O := O) 𝔭
  have l := loc_of ((K.U.nice_all (K.a Z) N).ge.trans (ker_mk (O := O) _).ge)
  have l0 : (cnd W fun _ => ∅).loc O n ≤ _ := (sup_le_sup_left (ideal_mono _ fun _ => Set.empty_subset _) _).trans l
  obtain ⟨z, rfl, z0⟩ : ∃ y : ∀ u : WildPrime D.K, Dec u.1 → Mat n (_ ⧸ 𝔭), y v = z ∧ ∀ u ≠ v, y u = 0 := ⟨Pi.single v z, Pi.single_eq_same _ _, fun _ h => Pi.single_eq_of_ne h _⟩
  have sup (u g i k) (h : z u g i k ≠ 0) : i ≠ k ∧ ¬ Out (up u.1) i k ∧ ¬ Across (Z u) i k := by
    rcases eq_or_ne u v with rfl | e; exacts [sup g i k h, by simp [z0 u e] at h]
  have E (u g) : ((uL O D.K n).c u g).y.map ((mkₐ O 𝔭).comp (toLoc O D.K n)) = ((uS O D.K n).c u g).y.map (mkₐ O 𝔭) := by ext; simp
  obtain ⟨d, t, -, e⟩ := FlaggedLoci.exists_tan_y l0 (zero_mem _) (fun _ _ _ => rfl) z (fun u g h => by rw [E, E]; rcases eq_or_ne u v with rfl | e; exacts [mul g h, by simp [z0 u e]])
    (fun u i k => by rcases eq_or_ne u v with rfl | e; exacts [cont i k, by rw [z0 u e]; exact .const 0]) fun u g i k h => ⟨(sup u g i k h).1, (sup u g i k h).2.1, rfl, id⟩
  obtain ⟨φ, _, φ1, φ2⟩ := FlaggedLoci.exists_dual t
  have s := sat_loc (f := φ) (W := W) (Z := fun _ => ∅) fun r m => TrivSqZeroExt.ext ((φ1 r).trans (l0 m)) ((φ2 r).trans (t.2 r m))
  have k := (ideal_le (Z := Z)).2 ⟨s.w, s.tri, s.chr, s.tors, s.wt, fun u g i k a => TrivSqZeroExt.ext ((φ1 _).trans ((sat_loc l).cut u g i k a))
    ((φ2 _).trans ((e ..).trans (by_contra fun h => (sup _ _ _ _ h).2.2 a)))⟩
  have k : (cnd W Z).loc O n ≤ jet t := sup_le (fun r m => ⟨l (Ideal.mem_sup_left m), t.2 r (Ideal.mem_sup_left m)⟩)
    fun r m => ⟨l (Ideal.mem_sup_right m), (φ2 r).symm.trans (congrArg TrivSqZeroExt.snd (k m))⟩
  obtain ⟨s, s0, H⟩ := K.U.lift_tan (K.a Z) N
  obtain ⟨d', t', h⟩ := H (mkₐ O 𝔭) (N.ge.trans (ker_mk _).ge) d ⟨t.1, fun r m => (k m).2⟩
  exact ⟨d', t', mkₐ O 𝔭 s, mt eq_zero_iff_mem.1 s0, fun g i k => by rw [← FlaggedLoci.toLoc_y, h, e], fun u n g i k => by rw [← FlaggedLoci.toLoc_y, h, e, z0 u n]; exact mul_zero _⟩
end

theorem sep (Z v) {i k} (m : (uS O D.K n).δ v (fb v) i - (uS O D.K n).δ v (fb v) k ∈ (cnd W Z).locus 𝔶 S) : i = k := by_contra fun ne => by
  obtain ⟨ν, a, b⟩ := FlaggedLoci.exists_unram v.1
  obtain ⟨d, t, e⟩ := K.tan_δ (K.nice (Z := Z) fun _ => le_rfl) (K.char Z) ne ν fun _ => a
  simpa using b.symm.trans ((e _).1 (t.2 _ m))
end Ok

variable (S W Z v j 𝔶) in
def col : Ideal (𝒰 O D.K n) := sat ((cnd W Z).all O n S ⊔ extra v j (uS O D.K n).toLoc) 𝔶

variable (S W Z v j 𝔶 𝔭) in
structure IsCol : Prop extends Nice ((cnd W Z).all O n S) 𝔭 𝔶 where
  ex : extra v j (uS O D.K n).toLoc ≤ 𝔭
  char : (p : 𝒰 O D.K n) ∉ 𝔭
  t : ∀ j, (uS O D.K n).t j ∉ 𝔭
  sep : ∀ u i k, i ≠ k → (uS O D.K n).δ u (fb u) i - (uS O D.K n).δ u (fb u) k ∈ 𝔭 → u = v ∧ (i = j.castSucc ∨ i = j.succ) ∧ (k = j.castSucc ∨ k = j.succ)
  ent : j.1 ∉ Z v → ((uS O D.K n).c v ((bas v).g 0)).y (ea v j) (ec v j) ∉ 𝔭

theorem Ok.isCol (K : Ok S W 𝔶) (st : v ∈ DistinguishedWildPrimes D ∧ (W v j = none ∨ W v (j + 1) = none)) (hZ : ∀ u, NonCollisionIndices v j u ⊆ Z u) : IsCol S W Z v j 𝔶 (col S W Z v j 𝔶) := by
  have q := K.U.smooth.prime
  have l (Z) : (cnd W Z).all O n S ≤ 𝔶 := sup_le K.U.smooth.mem (K.a Z).le
  have s := sat_of ((l fun _ => .univ).trans (ker_mk (O := O) _).ge)
  have x : extra v j (uS O D.K n).toLoc ≤ 𝔶 := (extra_le.2 fun g => ⟨by rw [base_δ K.U st.1, base_δ K.U st.1], fun _ i k =>
    if e : i = k then by rw [e, s.chr, base_δ K.U st.1, Matrix.one_apply_eq] else (s.cut v g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne e))).trans (Matrix.one_apply_ne e).symm⟩).trans (ker_mk (O := O) 𝔶).le
  have e : (extra v j (uL O D.K n)).map (toLoc O D.K n) = extra v j (uS O D.K n).toLoc := eq_of_forall_ge_iff fun I => by
    rw [← ker_mk (O := O) I, Ideal.map_le_iff_le_comap, extra_le]
    exact (extra_le (f := (mkₐ O I).comp (toLoc O D.K n))).trans (by simp only [AlgHom.comp_apply, FlaggedLoci.toLoc_δ, FlaggedLoci.toLoc_y])
  have sm := (K.U.smooth_loc q (l Z) le_rfl).sup (Ideal.map_le_iff_le_comap.1 (e.trans_le x))
  rw [e] at sm
  have := sm.cnl
  have N := K.U.nice (K.a Z)
  have := isCNL_quotient_of_nice N
  obtain ⟨B, _, _, _, f, _, su, k⟩ := exists_quot ((cnd W Z).locus 𝔶 S)
  have : (RingHom.ker f).IsPrime := by rw [k]; exact N.prime
  have : IsDomain B := (Ideal.quotientKerAlgEquivOfSurjective su).symm.toMulEquiv.isDomain
  have p0 : (p : B) ≠ 0 := by simpa [← k] using K.char Z
  obtain ⟨φ, φ0, φ1, φ2, φ3⟩ := exists_pt Z st.2 (f.comp (toLoc O D.K n)) (loc_of (N.ge.trans k.ge)) (fun _ _ => p) fun _ _ => p_mem f
  have z (r) (m : toLoc O D.K n r ∈ col S W Z v j 𝔶) : φ r = 0 :=
    have := isRegularLocalRing_quotient_cloc (O := O) st.2 (K.a Z).toValid hZ
    φ0 (sat_le ((isDomain_iff_prime _).1 (RegularLocalRings.isDomain _)) le_rfl (sm.le.trans (Ideal.comap_mono sm.mem)) (sm.comap_sat.le m))
  have δ0 (u g i) : f ((uS O D.K n).δ u g i) ≠ 0 := by simpa [FlaggedLoci.chr_apply] using ((Group.isUnit g).map (FlaggedLoci.chr (loc_of (N.ge.trans k.ge)) u i)).ne_zero
  refine ⟨⟨(sm.regAt' (isRegularLocalRing_quotient_cloc st.2 (K.a Z).toValid hZ)).isPrime_sat, le_sup_left.trans (le_sat q), sat_le q sm.mem le_rfl, FlaggedLoci.avoids_comap.1 fun u i l _ => ?_⟩,
    le_sup_right.trans (le_sat q), fun m => p0 (by simpa using z p (by simpa)), fun i m => K.t Z i (k.le ?_), fun u i l ne m => ?_, fun h m => ?_⟩
  · by_cases e : squash W v j u i = squash W v j u l
    · obtain ⟨g, h⟩ : ∃ g : Dec u.1, D.K.ε g.1 ≠ 1 := ⟨(bas u).g 0, fun e => (bas u).witness (by
        simp [Fld.σ, Fld.dε, e, Fld.q, (Fact.out : p.Prime).ne_zero, Classical.epsilon_singleton])⟩
      refine ⟨g, fun m => h (Units.ext (sub_eq_zero.1 ((algebraMap_padicIntHom_eq_zero_iff (O := O) p0).1 ?_)))⟩
      simpa [φ2, e, sub_eq_zero, δ0, epow] using z _ m
    · exact (N.avoids u e).imp fun g h m => h (k.le (by simpa [φ2] using z _ m))
  · simpa using (φ1 _ ⟨i, .inl rfl⟩).symm.trans (z _ (by simpa))
  · have : squash W v j u i = squash W v j u l := K.sep Z u (k.le (by simpa [φ2] using z ((uL O D.K n).δ u (fb u) i - (uL O D.K n).δ u (fb u) l) (by simpa)))
    unfold squash at this
    clear * - this ne
    grind
  · rw [← FlaggedLoci.toLoc_y] at m
    simpa [φ3, h, δ0, lin, (bas v).dual, p0] using z _ m

theorem Ok.col_nice (K : Ok S W 𝔶) (st : v ∈ DistinguishedWildPrimes D ∧ (W v j = none ∨ W v (j + 1) = none)) (hZ : ∀ u, NonCollisionIndices v j u ⊆ Z u) (l : ∀ u, Z' u ⊆ Z u) :
    Nice ((cnd W Z').locus 𝔶 S) (col S W Z v j 𝔶) 𝔶 ∧ col S W Z v j 𝔶 ≤ col S W (fun _ => .univ) v j 𝔶 := by
  have C := K.isCol st hZ
  have E := K.isCol st fun _ => Set.subset_univ _
  have le : col S W Z v j 𝔶 ≤ _ := sat_le E.prime (sup_le ((all_mono fun _ => Set.subset_univ _).trans E.ge) E.ex) E.le
  exact ⟨⟨C.prime, (K.U.sat_eq (K.a Z') ⟨E.prime, (K.U.locus_le_diag (K.a Z')).trans (sat_le E.prime E.ge E.le), E.le, E.avoids⟩).ge.trans
    (sat_le C.prime ((all_mono l).trans C.ge) le), C.le, C.avoids⟩, le⟩

theorem step_sq : (CharacterOrdering.step v j : CharacterOrdering D n) * .step v j = 1 := by rw [CharacterOrdering.step, ← Pi.mulSingle_mul]; simp
theorem step_self : (CharacterOrdering.step v j : CharacterOrdering D n) v = Equiv.swap j.castSucc j.succ := Pi.mulSingle_eq_same _ _
theorem step_ne {u} (h : u ≠ v) : (CharacterOrdering.step v j : CharacterOrdering D n) u = 1 := Pi.mulSingle_eq_of_ne h _

theorem δ_step {f : 𝒰 O D.K n →ₐ[O] B} (l : extra v j (uS O D.K n).toLoc ≤ RingHom.ker f) (u g i) : f ((uS O D.K n).δ u g (CharacterOrdering.step v j u i)) = f ((uS O D.K n).δ u g i) := by
  rcases eq_or_ne u v with rfl | h
  · rw [step_self]; exact Equiv.apply_swap_eq_self (v := fun i => f ((uS O D.K n).δ u g i)) (extra_le.1 l g).1 i
  · rw [step_ne h]; rfl

variable (W W' v j) in
def AdjacentCollision : Prop := ∀ u (i : Fin (n + 1)), W' u i = W u (CharacterOrdering.step v j u i)
theorem nxt (σ : CharacterOrdering D n) (b v j) : AdjacentCollision (σ.blk b).wt ((σ * .step v j).blk b).wt v j := fun u i => by rw [blk_apply, blk_apply]; rfl
theorem AdjacentCollision.symm (h : AdjacentCollision W W' v j) : AdjacentCollision W' W v j := fun u i => by rw [h, ← Equiv.Perm.mul_apply, ← Pi.mul_apply, step_sq]; rfl
theorem AdjacentCollision.st (h : AdjacentCollision W W' v j) (st : v ∈ DistinguishedWildPrimes D ∧ (W v j = none ∨ W v (j + 1) = none)) : v ∈ DistinguishedWildPrimes D ∧ (W' v j = none ∨ W' v (j + 1) = none) :=
  ⟨st.1, st.2.symm.imp (fun e => by simpa [step_self, e] using h v j.castSucc) fun e => by simpa [step_self, e] using h v j.succ⟩

theorem AdjacentCollision.col_le (h : AdjacentCollision W W' v j) : col S W' Z v j 𝔶 ≤ col S W Z v j 𝔶 := by
  refine sat_mono (sup_le (sup_le (le_sup_of_le_left le_sup_left) (le_of_forall_ge fun I l => ?_)) le_sup_right) le_rfl
  rw [← ker_mk (O := O) I] at l ⊢
  have s := sat_of (le_sup_left.trans l)
  exact ideal_le.2 ⟨s.w, s.tri, s.chr, s.tors, fun u g i k a b => (δ_step (le_sup_right.trans l) u g i).symm.trans (s.wt u g _ k (h u i ▸ a) b), s.cut⟩

theorem perm_sub (l : extra v j (uS O D.K n).toLoc ≤ 𝔭) (r) : permuteCharacters O (.step v j) r - r ∈ hecke 𝔭 := Ser.sub_mem _ (.id O _) (fun a => by
  rw [permuteCharacters_X]
  rcases a with (_ | ⟨u, g, i⟩) | _ | _ <;> simp only [permCo, AlgHom.id_apply, sub_self, zero_mem]
  have := Ideal.Quotient.eq.1 (δ_step (l.trans (ker_mk (O := O) _).ge) u g i)
  simpa [← data_δ, uT, Dat.of, Par.of] using this) r

end ArtinAllFields.EF.RankInduction₂.LociLemmas
