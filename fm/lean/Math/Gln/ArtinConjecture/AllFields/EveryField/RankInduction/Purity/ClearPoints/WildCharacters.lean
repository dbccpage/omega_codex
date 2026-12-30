import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.AllFields.Monodromy.PrincipalUnitPowers
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ClearPoints
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b c k : ℕ} {S : D.K.Lev} {𝔶 𝔰 : Ideal (𝒰 O D.K n)} {𝔠 𝔠' : Cond D.K}

variable (D) in
theorem exists_log : ∃ l : D.K.G →ₜ* Multiplicative ℤ_[p], ∀ g, l g = 1 ↔ D.K.ε g = 1 := by
  obtain ⟨P, co, inj, -, -, onto⟩ := OnePow.exists_pow (p := p) (by cases D.B; omega) dvd_rfl (NeZero.ne _)
  have (g : D.K.G) : ∃ x, P x = D.K.ε g := ((dvd_pow_self _ D.a_pos.ne').trans (D.K_mu g g.2)).elim fun a e => (onto a).imp fun _ h => h.trans (eq_add_of_sub_eq' e).symm
  choose l e using this
  have c : Continuous l := (co.isClosedEmbedding inj).continuous_iff.2 ((Units.continuous_val.comp (show Continuous D.K.ε by first | exact D.K.continuous_ε | exact (map_continuous (eps p)).comp continuous_subtype_val)).congr fun g => (e g).symm)
  refine ⟨⟨.mk' (fun g => .ofAdd (l g)) fun g h => show l (g * h) = l g + l h from inj (by simp [e, P.map_add_eq_mul]), c⟩, fun g => ?_⟩
  exact (inj.eq_iff (a := l g) (b := 0)).symm.trans (by simp [e])

theorem exists_pair (v : WildPrime D.K) : ∃ (ν μ : Dec v.1 →ₜ* Multiplicative ℤ_[p]) (g h : Dec v.1), (g.1.1 ∈ v.1.place.I ∧ D.K.ε g = 1) ∧ (h.1.1 ∈ v.1.place.I ∧ D.K.ε h = 1) ∧
    ν g = .ofAdd 1 ∧ μ h = .ofAdd 1 ∧ ν h = 1 := by
  have : CompactSpace (Dec v.1) := isCompact_iff_compactSpace.1 (v.1.place.isClosed_D.preimage (continuous_subtype_val (p := (· ∈ D.K.G)))).isCompact
  have cv : Continuous fun g : Dec v.1 => g.1.1 := by fun_prop
  let L : Dec v.1 →* Multiplicative ((Dec v.1 →ₜ* Multiplicative ℤ_[p]) → ℤ_[p]) := .mk' (fun g => .ofAdd fun ν => (ν g).toAdd) fun g h => funext fun ν => map_mul ν g h
  have cL : Continuous fun g => (L g).toAdd := continuous_pi fun ν => ν.continuous
  let ι := D.K.G.subtype.comp (Dec v.1).subtype
  let M₀ := ((v.1.place.I.comap ι).map L).toAddSubgroup'
  have cM : IsCompact M₀.carrier := (v.1.place.isClosed_I.preimage cv).isCompact.image cL
  let M : Submodule ℤ_[p] _ := ⟨M₀.toAddSubmonoid, fun a x m => PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => a • x ∈ M₀) a
    (cM.isClosed.preimage (continuous_id.smul continuous_const)) fun n => by rw [Nat.cast_smul_eq_nsmul]; exact M₀.nsmul_mem m n⟩
  let φ := (L ⟨frob v.1, frob_mem _⟩).toAdd
  have gen (g) : ∃ a : ℤ_[p], (L g).toAdd - a • φ ∈ M := by
    have cN : IsCompact (SetLike.coe (M ⊔ .span ℤ_[p] {φ})) := by rw [Submodule.coe_sup]; exact cM.add (Submodule.isCompact_of_fg (Submodule.fg_span_singleton φ))
    obtain ⟨g', m, e⟩ := (isFrob_frob v.1).D_le (H := ((M ⊔ .span ℤ_[p] {φ}).toAddSubgroup.toSubgroup.comap L).map ι)
      ((cN.isClosed.preimage cL).isCompact.image cv).isClosed
      (fun x m => ⟨⟨⟨x, m.2⟩, v.1.place.I_le_D m.1⟩, Submodule.mem_sup_left ⟨⟨⟨x, m.2⟩, v.1.place.I_le_D m.1⟩, m.1, rfl⟩, rfl⟩)
      ⟨⟨frob v.1, frob_mem _⟩, Submodule.mem_sup_right (Submodule.mem_span_singleton_self φ), rfl⟩ (show g.1.1 ∈ _ from ⟨g.2, g.1.2⟩)
    obtain rfl : g' = g := Subtype.ext (Subtype.ext e)
    obtain ⟨x, hx, y, hy, (e : x + y = (L g').toAdd)⟩ := Submodule.mem_sup.1 m
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨a, by rwa [← e, add_sub_cancel_right]⟩
  choose a m using gen
  obtain ⟨B⟩ := nonempty_locBasis D.f1 v.2
  have key (i j) (i0 : i ≠ 0) (j0 : j ≠ 0) (ne : j ≠ i) : ∃ (x : _) (g : Dec v.1), (x = i ∨ x = j) ∧ (g.1.1 ∈ v.1.place.I ∧ D.K.ε g = 1) ∧ B.l x g = .ofAdd 1 ∧ ∀ y, y ≠ i → y ≠ j → B.l y g = 1 := by
    wlog h : a (B.g i) ∣ a (B.g j) generalizing i j
    · obtain ⟨x, g, a, b, c, d⟩ := this j i j0 i0 ne.symm ((ValuationRing.dvd_total _ _).resolve_left h)
      exact ⟨x, g, a.symm, b, c, fun y u v => d y v u⟩
    obtain ⟨t, e⟩ := h
    obtain ⟨g, hg, eq⟩ : (L (B.g j)).toAdd - t • (L (B.g i)).toAdd ∈ M := by convert M.sub_mem (m (B.g j)) (M.smul_mem t (m (B.g i))) using 1; rw [e]; module
    have k (ν : Dec v.1 →ₜ* Multiplicative ℤ_[p]) : ν g = .ofAdd ((ν (B.g j)).toAdd - t * (ν (B.g i)).toAdd) := congrFun eq ν
    obtain ⟨l, hl⟩ := exists_log D
    have : l g = .ofAdd ((l (B.g j)).toAdd - t * (l (B.g i)).toAdd) := k (l.comp ⟨(Dec v.1).subtype, continuous_subtype_val⟩)
    exact ⟨j, g, .inr rfl, ⟨hg, (hl _).1 (by simp [this, (hl _).2 (B.eps i i0), (hl _).2 (B.eps j j0)])⟩, by simp [k, B.dual, ne], fun y u v => by simp [k, B.dual, u, v]⟩
  have : 100 * 1 ≤ v.1.place.locDeg D.K.G := le_trans (Nat.mul_le_mul_left _ (Nat.one_le_pow 4 (3 * D.N) (by simp))) (D.le_locDeg (M := D.K.K) inf_le_right D.K_le_F v.2)
  obtain ⟨x, g, e, mg, eg, -⟩ := key ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp) (by simp)
  obtain ⟨y, h, -, mh, eh, z⟩ := key ⟨3, by omega⟩ ⟨4, by omega⟩ (by simp) (by simp) (by simp)
  refine ⟨_, _, g, h, mg, mh, eg, eh, z x ?_ ?_⟩ <;> obtain rfl | rfl := e <;> simp

theorem exists_inertial (v : WildPrime D.K) : ∃ (ν : Dec v.1 →ₜ* Multiplicative ℤ_[p]) (g : Dec v.1), (g.1.1 ∈ v.1.place.I ∧ D.K.ε g = 1) ∧ ν g = .ofAdd 1 :=
  have ⟨ν, _, g, _, m, _, e, _⟩ := exists_pair v; ⟨ν, g, m, e⟩

theorem mem_iff (U : IsUnobstructed₃ 𝔶 S) (h : 𝔠.At 𝔶) (tie : 𝔠.tie = ∅) {v : WildPrime D.K} {i : Fin (n + 1)} (ν : Dec v.1 →ₜ* Multiplicative ℤ_[p]) {g} (one : ν g = .ofAdd 1)
    (unr : 𝔠.wt v i ≠ none → ∀ g : Dec v.1, g.1.1 ∈ v.1.place.I → ν g = 1) {I J : Finset _}
    (m : ∏ i ∈ I, (uS O D.K n).δ v g i - ∏ i ∈ J, (uS O D.K n).δ v g i ∈ 𝔠.locus 𝔶 S) : i ∈ I ↔ i ∈ J := by
  have N := U.nice h
  have q := N.prime
  obtain ⟨B, _, _, _, _, f, _, ker⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsDomain B) (_ : IsCNL B) (f : 𝒰 O D.K n →ₐ[O] B),
      IsLocalHom f ∧ ∀ r, f r = 0 ↔ r ∈ 𝔠.locus 𝔶 S := ⟨𝒰 O D.K n ⧸ 𝔠.locus 𝔶 S, _, _, inferInstance, U.isCompleteNoetherianLocal_locus h, mkₐ O _, FlaggedLoci.local_mk _, fun _ => eq_zero_iff_mem⟩
  obtain ⟨ν, rfl⟩ : ∃ μ : ∀ w : WildPrime D.K, Dec w.1 →ₜ* Multiplicative ℤ_[p], μ v = ν := ⟨Pi.mulSingle v ν, by simp⟩
  obtain ⟨u, hu, H⟩ := U.exists_tan h ⟨q, le_rfl, N.le, N.avoids⟩
  obtain ⟨d, hd, -, x⟩ := H f (fun r => (ker r).2) 0 (fun w g m => if w = v ∧ m = i then algebraMap O B (padicIntHom p O (ν w g).toAdd) else 0)
    ⟨fun _ _ => rfl, fun w g g' => by ext m; simp [ite_add_ite], fun w m => by
      have := (FlaggedLoci.analyticLocalRing_of_isLocalHom f).loc
      split_ifs; exacts [(IsCont.padic IsScal.p_mem (padicIntHom p O) (continuous_toAdd.comp (ν w).continuous)).localHom (algebraMap O B), .const 0],
      fun w g m => by ext; simp [Pres.hom_tors _ m], fun w g m a b => ite_eq_right_iff.2 (by rintro ⟨rfl, rfl⟩; simp [unr a _ b]), by simp [tie]⟩
  have k (I : Finset _) : d (∏ i ∈ I, (uS O D.K n).δ v g i) = (∑ j ∈ I, if j = i then f u else 0) * f (∏ i ∈ I, (uS O D.K n).δ v g i) := by
    induction I using Finset.cons_induction with
    | empty => simp [FlaggedLoci.tan_one hd]
    | cons j I _ ih => rw [Finset.prod_cons, hd.1, ih, x, map_mul, Finset.sum_cons]; by_cases e : j = i <;> simp [e, one, -Finset.sum_ite_eq'] <;> ring
  have un : IsUnit (∏ i ∈ J, (uS O D.K n).δ v g i) := IsUnit.prod_iff.2 fun j _ => by
    simpa [Sol.co, Loc.co, Par.co] using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (Summands₂.universalSolution_coord_mem (O := O) (.loc (.par (.δ v g j)))))
  have e := hd.2 _ m
  rw [← ker, map_sub, sub_eq_zero] at m
  rw [map_sub, sub_eq_zero, k, k, m, (un.map f).mul_left_inj, Finset.sum_ite_eq', Finset.sum_ite_eq'] at e
  simpa [ker, hu, not_iff_not] using e.congr_left (z := 0)

theorem ideal_mono {R : Type} [CommRing R] [Algebra O R] {P : Loc D.K n R}
    (wt : ∀ v i h, 𝔠.wt v i = some h → 𝔠'.wt v i = some h) (z : ∀ j : Fin n, j.1 ∈ 𝔠.zero → j.1 ∈ 𝔠'.zero) (cu : 𝔠.cut ≤ 𝔠'.cut) (t : 𝔠.tie ⊆ 𝔠'.tie) (m : 𝔠.modp → 𝔠'.modp) :
    𝔠.ideal O P ≤ 𝔠'.ideal O P := Ideal.span_mono fun _ (h : 𝔠.Eqn O _ _) => by
  induction h with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h a b => exact .wt v g i h (wt _ _ _ a) b
  | zero j h => exact .zero j (z j h)
  | cut v g i k h => exact .cut v g i k (h.imp fun _ => .imp_left (cu v ·))
  | half v g i k a b => exact .half v g i k (t a) b
  | tie v g i k a => exact .tie v g i k (t a)
  | modp a b c => exact .modp a (m b) c

theorem all_mono (wt : ∀ v i h, 𝔠.wt v i = some h → 𝔠'.wt v i = some h) (z : ∀ j : Fin n, j.1 ∈ 𝔠.zero → j.1 ∈ 𝔠'.zero) (cu : 𝔠.cut ≤ 𝔠'.cut) (t : 𝔠.tie ⊆ 𝔠'.tie) (m : 𝔠.modp → 𝔠'.modp) :
    𝔠.all O n S ≤ 𝔠'.all O n S := sup_le_sup_left (ideal_mono wt z cu t m) _

theorem blk_shift (v i) : (blk D (c + b)).wt v (c + i) = (blk D b).wt v i :=
  if_congr (and_congr_right' (by omega)) (by congr 2; push_cast; ring) rfl

theorem sub_δ (l : c + k ≤ n) (v g i) : subMap O D.K n c k ((uS O D.K k).δ v g i) = (uS O D.K n).δ v g (sh c i) := congrArg (·.δ v g i) (map_subMap (O := O) l)

theorem sameOn (l : c + k ≤ n) {v G I J} (h : SameOn (summand 𝔰 c k) v G I J) : SameOn 𝔰 v G (I.map ⟨_, Summands₂.sh_inj l⟩) (J.map ⟨_, Summands₂.sh_inj l⟩) := by
  simpa only [SameOn, Finset.card_map, Finset.prod_map, Ideal.mem_comap, map_sub, map_prod, sub_δ l, Function.Embedding.coeFn_mk] using h

theorem sep_summand (l : c + k ≤ n) (h : Sep (c + b) 𝔰) : Sep b (summand 𝔰 c k) := fun v I J w s => Finset.map_injective _ (h v _ _ (by
  simpa only [← Finset.map_union, Finset.forall_mem_map, Function.Embedding.coeFn_mk, FlaggedLoci.sh_val _ l, blk_shift] using w) (sameOn l s))

theorem diag_summand (l : c + k ≤ n) {P} (h : (Cond.diag { blk D (c + b) with zero := .univ, modp := P }).all O n S ≤ 𝔰) :
    (Cond.diag { blk D b with zero := .univ, modp := P }).all O k S ≤ summand 𝔰 c k := by
  refine le_trans ?_ ((Cond.all_le_summand l fun _ _ _ => by trivial).trans (Ideal.comap_mono h))
  exact all_mono (fun v i _ => (blk_shift v i).trans) (fun _ => id) (fun _ _ => id) (fun _ => id) id

end ArtinAllFields.EF.RankInduction₂.Purity₃.ClearPoints
