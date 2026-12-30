import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.LinearPencil
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Ideal.Quotient TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [IsScal p O] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K n)}

theorem std_blk : (blk D b).Std n b := ⟨fun _ _ _ => rfl, nofun⟩

theorem inner_blk (U : IsUnobstructed₃ 𝔶 S) {I} (l : I ≤ (blk D b).locus 𝔶 S) : RankInduction₂.Inner I ((blk D b).locus 𝔶 S) 𝔶 := by
  have a := U.at_of_std (std_blk (b := b))
  refine ⟨{ U.nice a with ge := l }, (U.p_mem a).1, fun j => (U.t_mem a j).1, fun v i k lt h => ?_⟩
  obtain ⟨u, ne, s⟩ := U.spansAt a std_blk (v := v) rfl id
  have c (g i) := (U.nice a).ge (Ideal.mem_sup_right (Ideal.subset_span (.chr v g i)))
  generalize (blk D b).locus 𝔶 S = Y at *
  let ℓ : Mat n (𝒰 O D.K n) →ₗ[𝒰 O D.K n] 𝒰 O D.K n := Matrix.entryLinearMap _ _ i i - Matrix.entryLinearMap _ _ k k
  suffices u • .single i i 1 ∈ Submodule.comap ℓ Y from (ne (by simpa [ℓ, lt.ne] using this)).elim
  refine SetLike.le_def.1 ?_ (s (.single i i 1) fun a b o => Matrix.single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; simp [Out] at o))
  refine sup_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_)) (Submodule.smul_le.2 fun r m y _ => ?_)
  · simpa [ℓ] using sub_mem (add_mem (c g i) (h g)) (c g k)
  · rw [Submodule.mem_comap, map_smul]; exact Y.mul_mem_right _ m

theorem cont_a {G : Type} [TopologicalSpace G] {x : G → El n B} (c : ∀ a : ElementCoordinate n, IsCont B fun g => a.val (x g)) (t j) : IsCont B fun g => (x g).a t j := by
  let C : Subalgebra B (G → B) := { carrier := {f | IsCont B f}, add_mem' := IsCont.add, mul_mem' := IsCont.mul, algebraMap_mem' := IsCont.const }
  refine IsCont.congr (El.a (algebraMap B C ∘ t) (ElementCoordinate.of fun a => ⟨_, c a⟩) j).2 fun g => ?_
  let e : C →+* B := (Pi.evalRingHom _ g).comp C.val.toRingHom
  refine (Rep.map_a (f := e) ..).trans ?_
  rw [← Rep.of_val (El.map e (ElementCoordinate.of _)), ← Rep.of_val (x g)]
  simp only [Rep.val_map, Rep.val_of]; rfl

theorem exists_mix [IsCNL B] [Algebra O B] {P : Sol D.K n B} (s : IsSol T P) (l : S.DeepLE T) (σ ζ : B →+* B) (ψ : Fin n → B →+* B) [IsLocalHom σ] [IsLocalHom ζ] [∀ j, IsLocalHom (ψ j)]
    (e : ∀ j x, σ (P.t j) * (ψ j x - ζ x) = σ x - ζ x) (reg : ∀ j, IsLeftRegular (σ (P.t j))) (low : IsSol S (P.map ζ)) (η : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, P.η v i = 0)
    (eqn : ∀ r, (blk D b).Eqn O (P.map σ).toLoc r → r = 0) : ∃ Q, IsSol S Q ∧ Q.dat = (P.map σ).dat ∧ (∀ r, (blk D b).Eqn O Q.toLoc r → r = 0) ∧
      ∀ c, Q.co c = (P.map σ).co c ∨ ∃ j x, Q.co c = (P.map σ).co c + (ψ j x - ζ x) := by
  let Ψ (g : El n B) : El n B := ⟨(g.map σ).y, fun j => σ (g.e j) + (ψ j (g.a P.t j) - ζ (g.a P.t j))⟩
  have a (g j) : (Ψ g).a (σ ∘ P.t) j = ζ (g.a P.t j) := by
    have : σ (g.a P.t j) = minor (σ ∘ P.t) j (g.map σ).y - σ (P.t j) * σ (g.e j) := Rep.map_a ..
    change minor (σ ∘ P.t) j (g.map σ).y - σ (P.t j) * (_ + _) = _
    linear_combination -this - e j (g.a P.t j)
  have ext {g h : El n B} (y : g.y = h.y) (a : ∀ j, g.a (σ ∘ P.t) j = h.a (σ ∘ P.t) j) : g = h := El.ext y (funext fun j => reg j (by simpa [El.a, y] using a j))
  have one : Ψ 1 = 1 := ext (by simp [Ψ]) (by simp [a])
  have mul (g h) : Ψ (groupLaw₂ P.t g h) = groupLaw₂ (σ ∘ P.t) (Ψ g) (Ψ h) := ext (by simp only [Ψ, map_groupMul, groupMul_y_eq_algebraMul]) (by simp [a])
  have hom {G : Type} [Group G] [TopologicalSpace G] {x : G → _} (h : IsHom P.t x) : IsHom (σ ∘ P.t) fun g => Ψ (x g) := by
    have c (f : B →+* B) [IsLocalHom f] {y : G → B} (h : IsCont B y) : IsCont B fun g => f (y g) := isCont_self_iff.2 fun m g => (isCont_self_iff.1 h m g).mono fun _ k =>
      map_sub f .. ▸ Ideal.le_comap_pow f m (Ideal.pow_right_mono (maximalIdeal_comap f).ge m k)
    refine ⟨by rw [h.one, one], by simp [h.mul, mul], ?_⟩
    rintro (⟨i, k⟩ | j)
    exacts [(c σ (h.cont (.y i k))).congr fun g => (Rep.val_map σ (x g) (.y i k)).symm, (c σ (h.cont (.e j))).add ((c (ψ j) (cont_a h.cont _ j)).sub (c ζ (cont_a h.cont _ j)))]
  have s' := s.map σ
  refine ⟨{ P.map σ with c := fun v g => Ψ (P.c v g), x := fun g => Ψ (P.x g), j := fun v => Ψ (P.j v) }, Rep.sol_lower ?_ l fun v _ m => ?_, rfl, fun r h => ?_, ?_⟩
  · exact ⟨⟨s'.chr, fun v => hom (s.comp v), fun v g m => ⟨(s'.tors v g m).1, fun j => (a ..).trans (by rw [(s.tors v g m).2, map_one])⟩⟩, hom s.rep,
      fun g m => (congrArg Ψ (s.unr g m)).trans one, s'.chart, s'.η_zero, fun v g => (mul ..).symm.trans ((congrArg Ψ (s.frame v g)).trans (mul ..))⟩
  · have z : (P.map σ).η v = 0 := funext (by simp [η v m])
    have u : (P.x _).map ζ = 1 := low.unr (tau v.1) ⟨v.1.place, mt S.mem_primes.2 m, (isTau_tau v.2).1.1.1⟩
    exact ⟨z, congrArg El.e (ext (g := Ψ (P.x (tau v.1))) (h := 1) ((s'.chart v).trans (by rw [z]; simp [orderPolyShift])) fun j => by rw [a, Rep.map_a, u, a_one, a_one])⟩
  · cases h with
    | w => exact eqn _ .w
    | tri v g i k o => exact eqn _ (.tri v g i k o)
    | chr v g i => exact eqn _ (.chr v g i)
    | tors v g j m => simpa [Ψ, (s.tors v g m).2] using eqn _ (.tors v g j m)
    | wt v g i h a b => exact eqn _ (.wt v g i h a b)
    | cut v g i k o => exact eqn _ (.cut v g i k o)
    | _ => exact False.elim ‹_›
  · rintro ((_ | _ | ⟨_, _, _ | j⟩) | ⟨_, _ | j⟩ | _ | ⟨_, _ | j⟩) <;> first | exact .inr ⟨j, _, rfl⟩ | exact .inl rfl

theorem tan_lower [IsCNL B] [IsDomain B] [Algebra O B] {f : 𝒰 O D.K n →ₐ[O] B} [IsLocalHom f] (l : S.DeepLE T) (kS : sols O n S ≤ RingHom.ker f)
    (kT : (blk D b).all O n T ≤ RingHom.ker f) (ht : ∀ j, f ((uS O _ n).t j) ≠ 0) {I : Ideal _} {d} (hd : d ∈ Tan f I) (le : (blk D b).all O n T ≤ I)
    (η : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, d ((uS O _ n).η v i) = 0) {r v} (nv : f v ≠ 0) (m : v * data O _ n r ∈ (blk D b).all O n S) : d (data O _ n r) = 0 := by
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  obtain ⟨φ, _, h₁, h₂⟩ := FlaggedLoci.exists_dual hd
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom φ
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have k : (blk D b).all O n T ≤ RingHom.ker φ := fun r m => TrivSqZeroExt.ext ((h₁ r).trans (kT m)) ((h₂ r).trans (hd.2 r (le m)))
  obtain ⟨σ, s₁, s₂⟩ : ∃ σ : B → DualNumber B →ₐ[O] DualNumber B, (∀ c x, (σ c x).fst = x.fst) ∧ ∀ c x, (σ c x).snd = c * x.snd :=
    ⟨fun c => (TrivSqZeroExt.map (LinearMap.mulLeft B c)).restrictScalars O, by simp, by simp⟩
  have lo (c) : IsLocalHom (σ c) := ⟨by simp [isUnit_iff_isUnit_fst, s₁]⟩
  have lo' (c) : IsLocalHom (σ c).toRingHom := ⟨(lo c).1⟩
  have reg {x : DualNumber B} (n : x.fst ≠ 0) : IsLeftRegular x := isLeftRegular_of_non_zero_divisor _ fun y e => by
    have a : y.fst = 0 := by simpa [n] using congrArg fst e
    exact TrivSqZeroExt.ext a (by simpa [n, a] using congrArg snd e)
  obtain ⟨u, u0, dv⟩ : ∃ u ≠ 0, ∀ j, f ((uS O _ n).t j) ∣ u := ⟨_, Finset.prod_ne_zero_iff.2 fun j _ => ht j, fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j)⟩
  choose c hc using dv
  have eqn (g : 𝒰 O D.K n →ₐ[O] DualNumber B) : (blk D b).ideal O (uS O _ n).toLoc ≤ RingHom.ker g ↔ ∀ r, (blk D b).Eqn O ((uS O _ n).map g).toLoc r → r = 0 := by
    rw [← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal]; exact Ideal.span_eq_bot
  have := Rep.local_comp (σ 0) φ
  obtain ⟨Q, sol, dat, eq, co⟩ := exists_mix (O := O) (b := b) ((sols_le_ker φ).1 (le_sup_left.trans k)) l (σ u).toRingHom (σ 0).toRingHom (fun j => (σ (c j)).toRingHom)
    (fun j x => by ext <;> simp [s₁, s₂, h₁, hc j, mul_assoc]) (fun j => reg (((s₁ _ _).trans (h₁ _)).trans_ne (ht j)))
    ((sols_le_ker ((σ 0).comp φ)).1 fun r m => TrivSqZeroExt.ext (by simpa [s₁, h₁] using kS m) (by simp [s₂]))
    (fun v m i => TrivSqZeroExt.ext ((h₁ _).trans (congrFun (((sols_le_ker f).1 kS).η_zero v m) i)) ((h₂ _).trans (η v m i)))
    ((eqn ((σ u).comp φ)).1 fun r m => (congrArg (σ u) (k (Ideal.mem_sup_right m))).trans (map_zero _))
  replace co (a) : (Q.co a).fst = f (Ser.X O a) := by
    have : ((uS O D.K n).map φ).co a = φ (Ser.X O a) := (Rep.sol_co_map φ.toRingHom _ a).trans (congrArg φ (Rep.sol_co_of _ a))
    obtain e | ⟨j, x, e⟩ := co a <;> rw [e, Rep.sol_co_map, this] <;> simp [s₁, h₁]
  have mx (a) : Q.co a ∈ maximalIdeal _ := fun u => Rep.X_mem f a (co a ▸ isUnit_iff_isUnit_fst.1 u)
  obtain ⟨g, rfl, X⟩ : ∃ g : 𝒰 O D.K n →ₐ[O] DualNumber B, (uS O D.K n).map g = Q ∧ ∀ a, g (Ser.X O a) = Q.co a := ⟨_, Sol.map_hom mx, Ser.ev_X mx⟩
  simp only [← X] at mx co
  have := (Ser.isLocalHom_iff g).2 mx
  have := Rep.local_comp g (data O D.K n)
  have e := Ser.hom_ext (g.comp (data O D.K n)) (((σ u).comp φ).comp (data O D.K n)) fun a => by
    have k (g : 𝒰 O D.K n →+* DualNumber B) : g (data O D.K n (Ser.X O a)) = ((uS O D.K n).map g).dat.co a := by rw [InnerPoints.data_X, Sol.dat_map, Rep.dat_co_map]
    exact (k g.toRingHom).trans ((congrArg (Dat.co · a) dat).trans (k ((σ u).comp φ).toRingHom).symm)
  have z : g _ = 0 := sup_le ((sols_le_ker g).2 sol) ((eqn g).2 eq) m
  rw [map_mul, (reg (x := g v) ((AlgHom.congr_fun (Ser.hom_ext f ((fstHom O B B).comp g) fun a => (co a).symm) v).symm.trans_ne nv)).mul_left_eq_zero_iff, ← g.comp_apply, e] at z
  simpa [s₂, h₂, u0] using congrArg snd z

theorem cut_level (y : IsBase A 𝔶) (hT : D.IsLevel A.set T) (l : S.DeepLE T) (U : IsUnobstructed₃ 𝔶 S) (U' : IsUnobstructed₃ 𝔶 T) {K : Ideal (𝕋 O D.K n)} [IsNoetherianRing (_ ⧸ K)]
    (ge : hecke ((blk D b).locus 𝔶 T) ≤ K) (le : K ≤ hecke ((blk D b).locus 𝔶 S)) (η : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, (uT O _ n).η v i ∈ K) :
    hecke ((blk D b).locus 𝔶 S) ≤ sat (K ⊔ hecke ((blk D b).locus 𝔶 S) ^ 2) (hecke ((blk D b).locus 𝔶 S)) := by
  have a := U.at_of_std (std_blk (b := b))
  have inn := inner_blk U (locus_mono le_rfl l.le U U' std_blk.valid a)
  have st := U.sat_eq a (inner_blk U le_rfl).toNice
  have all := (U.nice a).ge
  have := U.isCompleteNoetherianLocal_locus a
  generalize (blk D b).locus 𝔶 S = Y at *
  have q := inn.prime
  refine fun r m => LociLemmas.mem_sq (p := p) le (by simpa using inn.char) m fun d hd => ?_
  let i := Ideal.quotientMapₐ (I := hecke Y) Y (data O D.K n) le_rfl
  obtain ⟨u, u0, d', t, e⟩ := Inner.exists_tan (wt := (blk D b).wt) y hT U' a rfl inn (d := i.toLinearMap ∘ₗ d)
    ⟨fun a b => (congrArg i (hd.1 a b)).trans (by rw [map_add, map_mul, map_mul]; rfl), fun r m => (congrArg i (hd.2 r (ge m))).trans (map_zero i)⟩
  have : IsLocalHom (mkₐ O Y) := ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk Y) mk_surjective).1⟩
  obtain ⟨v, nv, k⟩ := (mem_sat q).1 (st.ge m)
  have z := tan_lower (f := mkₐ O Y) l ((le_sup_left.trans all).trans Ideal.mk_ker.ge) (((U'.nice a).ge.trans inn.ge).trans Ideal.mk_ker.ge) (fun j => mt eq_zero_iff_mem.1 (inn.t j)) t (U'.nice a).ge
    (fun v m k => (congrArg d' (InnerPoints.data_X (.η v k))).symm.trans ((e ((uT O _ n).η v k)).trans (by simp [hd.2 _ (η v m k)]))) (mt eq_zero_iff_mem.1 nv) k
  rw [e, mul_eq_zero_iff_left u0] at z
  exact (map_eq_zero_iff i (Ideal.quotientMap_injective (f := (data O D.K n).toRingHom))).1 z

end ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
