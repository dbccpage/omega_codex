import abc


class Object(abc.ABC):
    def __init__(self, name):
        self.name = name

    def __repr__(self):
        return f"Object('{self.name}')"

class Morphism(abc.ABC):
    def __init__(self, domain: Object, codomain: Object, name: str):
        self.domain = domain
        self.codomain = codomain
        self.name = name

    def __repr__(self):
        return f"Morphism('{self.name}': {self.domain.name} -> {self.codomain.name})"

class Subobject(abc.ABC):
    def __init__(self, inclusion_morphism: Morphism):
        if not isinstance(inclusion_morphism, Morphism):
            raise TypeError("inclusion_morphism must be an instance of Morphism")
        self.inclusion = inclusion_morphism
        self.object = inclusion_morphism.codomain

    @property
    def name(self):
        return f"Subobject of {self.object.name} via {self.inclusion.name}"

    def __repr__(self):
        return self.name

class Topos:
    def __init__(self, name: str = "GenericTopos"):
        self.name = name
        self.Omega = Object("Omega")
        self.SubobjectClassifier = self.Omega
        self.terminal_object = Object("Terminal")
        self.pullback_cache = {}
        self.pushout_cache = {}
        self.exponential_cache = {}

    def _create_object(self, name: str) -> Object:
        return Object(name)

    def _create_morphism(self, domain: Object, codomain: Object, name: str) -> Morphism:
        return Morphism(domain, codomain, name)

    def _create_subobject(self, inclusion_morphism: Morphism) -> Subobject:
        return Subobject(inclusion_morphism)

    def get_subobject_classifier(self) -> Object:
        return self.Omega

    def get_terminal_object(self) -> Object:
        return self.terminal_object

    def _pullback(self, m1: Morphism, m2: Morphism) -> tuple[Morphism, Morphism]:
        if (m1, m2) in self.pullback_cache:
            return self.pullback_cache[(m1, m2)]
        if (m2, m1) in self.pullback_cache:
            return self.pullback_cache[(m2, m1)]

        if m1.codomain != m2.codomain:
            raise ValueError("Morphisms must have the same codomain for pullback.")

        pb_obj_name = f"PB({m1.name}, {m2.name})"
        pb_obj = self._create_object(pb_obj_name)

        pb_m1_name = f"pb_{m1.name}"
        pb_m1 = self._create_morphism(pb_obj, m1.domain, pb_m1_name)

        pb_m2_name = f"pb_{m2.name}"
        pb_m2 = self._create_morphism(pb_obj, m2.domain, pb_m2_name)

        result = (pb_m1, pb_m2)
        self.pullback_cache[(m1, m2)] = result
        return result

    def _pushout(self, m1: Morphism, m2: Morphism) -> tuple[Morphism, Morphism]:
        if (m1, m2) in self.pushout_cache:
            return self.pushout_cache[(m1, m2)]
        if (m2, m1) in self.pushout_cache:
            return self.pushout_cache[(m2, m1)]

        if m1.domain != m2.domain:
            raise ValueError("Morphisms must have the same domain for pushout.")

        po_obj_name = f"PO({m1.name}, {m2.name})"
        po_obj = self._create_object(po_obj_name)

        po_m1_name = f"po_{m1.name}"
        po_m1 = self._create_morphism(m1.codomain, po_obj, po_m1_name)

        po_m2_name = f"po_{m2.name}"
        po_m2 = self._create_morphism(m2.codomain, po_obj, po_m2_name)

        result = (po_m1, po_m2)
        self.pushout_cache[(m1, m2)] = result
        return result

    def _exponential(self, domain: Object, codomain: Object) -> Object:
        exp_obj_name = f"{domain.name}^{codomain.name}"
        if exp_obj_name in self.exponential_cache:
            return self.exponential_cache[exp_obj_name]

        exp_obj = self._create_object(exp_obj_name)

        eval_domain_obj = self._create_object(f"({domain.name} x {codomain.name})")
        eval_m = self._create_morphism(eval_domain_obj, codomain, "eval")

        self.exponential_cache[exp_obj_name] = exp_obj
        return exp_obj

    def _complement_in_omega(self, truth_value_obj: Object) -> Object:
        if truth_value_obj.name == "True":
            return self.create_object("False")
        elif truth_value_obj.name == "False":
            return self.create_object("True")
        else:
            complement_name = f"¬{truth_value_obj.name}"
            return self.create_object(complement_name)

    def create_object(self, name: str) -> Object:
        return self._create_object(name)

    def create_morphism(self, domain: Object, codomain: Object, name: str) -> Morphism:
        return self._create_morphism(domain, codomain, name)

    def create_subobject(self, inclusion_morphism: Morphism) -> Subobject:
        return self._create_subobject(inclusion_morphism)

class ToposLogic:
    def __init__(self, topos: Topos):
        self.topos = topos
        self.Omega = topos.get_subobject_classifier()
        self.terminal = topos.get_terminal_object()

    def _prop_to_subobject(self, proposition_repr) -> Subobject:
        if isinstance(proposition_repr, Subobject):
            return proposition_repr
        elif isinstance(proposition_repr, Object):
            if proposition_repr.name == "True":
                true_map = self.topos._create_morphism(self.terminal, self.Omega, "true_map_True")
                return self.topos._create_subobject(true_map)
            elif proposition_repr.name == "False":
                false_map = self.topos._create_morphism(self.terminal, self.Omega, "false_map_False")
                return self.topos._create_subobject(false_map)
            else:
                raise ValueError(f"Cannot directly convert generic Object '{proposition_repr.name}' to Subobject for logical operations.")
        elif isinstance(proposition_repr, Morphism):
            if proposition_repr.codomain == self.Omega and proposition_repr.domain == self.terminal:
                return self.topos._create_subobject(proposition_repr)
            else:
                raise ValueError("Morphisms must be characteristic maps (to Omega, from Terminal or other relevant object) to represent propositions.")
        else:
            raise TypeError("Proposition representation must be a Subobject, Object, or Morphism.")

    def conjunction(self, prop_a, prop_b) -> Subobject:
        sub_a = self._prop_to_subobject(prop_a)
        sub_b = self._prop_to_subobject(prop_b)

        if not (isinstance(prop_a, Morphism) and prop_a.codomain == self.Omega and prop_a.domain == self.terminal):
            raise ValueError("Conjunction requires propositions represented as morphisms from the terminal object to Omega.")
        if not (isinstance(prop_b, Morphism) and prop_b.codomain == self.Omega and prop_b.domain == self.terminal):
            raise ValueError("Conjunction requires propositions represented as morphisms from the terminal object to Omega.")

        pb_morphism, _ = self.topos._pullback(prop_a, prop_b)
        conjunction_subobject = self.topos._create_subobject(pb_morphism)
        return conjunction_subobject

    def disjunction(self, prop_a, prop_b) -> Subobject:
        if not (isinstance(prop_a, Morphism) and prop_a.codomain == self.Omega and prop_a.domain == self.terminal):
            raise ValueError("Disjunction requires propositions represented as morphisms from the terminal object to Omega.")
        if not (isinstance(prop_b, Morphism) and prop_b.codomain == self.Omega and prop_b.domain == self.terminal):
            raise ValueError("Disjunction requires propositions represented as morphisms from the terminal object to Omega.")

        po_m1, po_m2 = self.topos._pushout(prop_a, prop_b)
        disjunction_subobject = self.topos._create_subobject(po_m1)
        return disjunction_subobject

    def implication(self, prop_a, prop_b) -> Object:
        sub_a = self._prop_to_subobject(prop_a)
        sub_b = self._prop_to_subobject(prop_b)

        # Construct the exponential object A^B
        exp_obj = self.topos._exponential(sub_a.object, sub_b.object)
        return exp_obj

    def negation(self, prop_a) -> Object:
        sub_a = self._prop_to_subobject(prop_a)
        return self.topos._complement_in_omega(sub_a.object)

    def verify_proof(self, proposition, proof_morphism) -> bool:
        """\
        Verify that the given proof morphism corresponds to a valid proof
        of the proposition within the internal logic of the topos.
        This would involve checking the universal properties, commutative
        diagrams, and other categorical constructions.
        For this simulation, we'll simply check that the proposition
        and proof_morphism are compatible.
        """
        prop_subobject = self._prop_to_subobject(proposition)
        if isinstance(proof_morphism, Morphism) and proof_morphism.codomain == prop_subobject.object:
            return True
        else:
            return False
