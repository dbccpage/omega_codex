"""Ordinary teamwork imports independently of optional runtime composition.

These fresh-process source checks complement the separate installed-wheel
probe. Public runtime exports still resolve their real implementation.
"""

import subprocess
import sys
import textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def run_isolated(tmp_path, source):
    import site

    user_site = site.getusersitepackages()
    result = subprocess.run([sys.executable, "-I", "-c",
        "import sys\nsys.path.insert(0, " + repr(str(ROOT)) + ")\n"
        + "if " + repr(user_site) + " not in sys.path: sys.path.append(" + repr(user_site) + ")\n"
        + textwrap.dedent(source)],
        cwd=tmp_path, capture_output=True, text=True, timeout=60)
    assert result.returncode == 0, result.stdout + result.stderr


def test_teamwork_imports_when_full_runtime_is_unavailable(tmp_path):
    run_isolated(tmp_path, """
        import importlib
        import importlib.abc
        class NoOptionalRuntime(importlib.abc.MetaPathFinder):
            def find_spec(self, fullname, path, target=None):
                if fullname == 'omega_engine_woland.runtime':
                    raise ModuleNotFoundError('OPTIONAL_RUNTIME_UNAVAILABLE: ' + fullname)
        sys.meta_path.insert(0, NoOptionalRuntime())
        import omega_engine_woland
        import omega_engine_woland.controllers
        assert 'omega_engine_woland.controllers.woland_bout_controller' not in sys.modules
        assert 'omega_engine_woland.controllers.woland_controller' not in sys.modules
        from omega_engine_woland.use_cases.teamwork import HostAcceptanceRequirement, next_action, observe
        from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run, run_hella_check
        from omega_engine_woland.use_cases.teamwork_pfp import prepare_teamwork_turn
        req = HostAcceptanceRequirement(source_id='a' * 64, checker_id='installed.exact-arithmetic.v1', operation=('host-exact-arithmetic-check',))
        run = create_teamwork_run('Solve a nontrivial task', historical_v3=True, acceptance_check=req)
        run = observe(run, run_hella_check(next_action(run)))
        turn = prepare_teamwork_turn(next_action(run))
        assert turn.binding['attempt_id']
        assert 'omega_engine_woland.runtime' not in sys.modules
        try:
            omega_engine_woland.build_woland_service
        except ModuleNotFoundError as exc:
            assert 'OPTIONAL_RUNTIME_UNAVAILABLE' in str(exc)
        else:
            raise AssertionError('A missing optional runtime must remain an explicit failure')
    """)


def test_all_public_exports_resolve_to_the_original_implementation(tmp_path):
    run_isolated(tmp_path, """
        import importlib
        import omega_engine_woland as package
        import omega_engine_woland.controllers as controllers
        expected = {
            'CodaEvaluationAdapter', 'CodaEvaluationResult', 'DualWitnessCertificate',
            'LggrGluingAdapter', 'LggrGluingResult', 'ResearchEvidenceEnvelopeV1',
            'ResearchTaskContractV1', 'SymbolGameRequestV1', 'WolandBoutOutcomeV1',
            'WolandBoutReceiptV1', 'WolandBoutRequestV1', 'WolandSwarmController',
            'WolandSwarmDeliberation', 'WolandSwarmService',
            'build_woland_service',
            'default_pfp_model_port', 'default_pfp_seat_transport',
            'load_woland_council_profile', 'render_7act_novella',
        }
        assert set(package.__all__) == expected
        assert set(controllers.__all__) == {'WolandBoutController', 'WolandSwarmController'}
        for surface in (package, controllers):
            assert set(surface.__all__).issubset(dir(surface))
            for name in surface.__all__:
                module_name, attribute = surface._EXPORTS[name]
                implementation = getattr(importlib.import_module(module_name, surface.__name__), attribute)
                assert getattr(surface, name) is implementation
                assert surface.__dict__[name] is implementation
            try:
                surface.no_such_public_export
            except AttributeError:
                pass
            else:
                raise AssertionError('Unknown names must not masquerade as optional exports')
    """)
